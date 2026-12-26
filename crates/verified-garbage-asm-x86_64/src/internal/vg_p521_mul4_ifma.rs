// Prototype for benchmarking only (bench branch): two-level Karatsuba P-521 product.
#![allow(dead_code)]
#[allow(clippy::unreadable_literal)]
#[repr(C, align(32))]
pub(crate) struct KTab(pub [u64; 60]);
pub(crate) static VG_P521_KAR: KTab = KTab([1407374883553277, 1407374883553277, 1407374883553277, 1407374883553277, 1125899906842623, 1125899906842623, 1125899906842623, 1125899906842623, 844424930131965, 844424930131965, 844424930131965, 844424930131965, 562949953421309, 562949953421309, 562949953421309, 562949953421309, 422212465065983, 422212465065983, 422212465065983, 422212465065983, 140737488355327, 140737488355327, 140737488355327, 140737488355327, 422212465065979, 422212465065979, 422212465065979, 422212465065979, 140737488355324, 140737488355324, 140737488355324, 140737488355324, 140737488355325, 140737488355325, 140737488355325, 140737488355325, 140737488355326, 140737488355326, 140737488355326, 140737488355326, 137359788634799640, 137359788634799640, 137359788634799640, 137359788634799640, 206039682952199216, 206039682952199216, 206039682952199216, 206039682952199216, 274719577269598792, 274719577269598792, 274719577269598792, 274719577269598792, 68679894317399576, 68679894317399576, 68679894317399576, 68679894317399576, 281474976710655, 281474976710655, 281474976710655, 281474976710655]);

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p521_mul4_ifma() {
    core::arch::naked_asm!(
        r#"vmovdqu64 ymm31, YMMWORD PTR [r10]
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
vmovdqu64 ymm9, YMMWORD PTR [r10]
vpaddq ymm9, ymm10, ymm9
vmovdqu64 ymm10, YMMWORD PTR [r10+96]
vpandq ymm10, ymm31, ymm10
vmovdqu64 ymm8, YMMWORD PTR [r10+64]
vpandq ymm8, ymm30, ymm8
vmovdqu64 ymm7, YMMWORD PTR [r10+96]
vpandq ymm7, ymm29, ymm7
vmovdqu64 ymm6, YMMWORD PTR [r10+64]
vpandq ymm6, ymm28, ymm6
vmovdqu64 ymm5, YMMWORD PTR [r10+64]
vpandq ymm5, ymm27, ymm5
vmovdqu64 ymm4, YMMWORD PTR [r10+96]
vpandq ymm4, ymm26, ymm4
vmovdqu64 ymm3, YMMWORD PTR [r10+64]
vpandq ymm3, ymm25, ymm3
vmovdqu64 ymm2, YMMWORD PTR [r10+64]
vpandq ymm2, ymm24, ymm2
vmovdqu64 ymm1, YMMWORD PTR [r10+96]
vpandq ymm1, ymm23, ymm1
vmovdqu64 ymm0, YMMWORD PTR [r10+64]
vpandq ymm0, ymm22, ymm0
vmovdqu64 YMMWORD PTR [rdi+4736], ymm21
vmovdqu64 ymm21, YMMWORD PTR [r10+64]
vpandq ymm21, ymm9, ymm21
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
vpsrlq ymm9, ymm9, 47
vpaddq ymm10, ymm10, ymm9
vpaddq ymm31, ymm8, ymm31
vpaddq ymm30, ymm7, ymm30
vpaddq ymm29, ymm6, ymm29
vpaddq ymm28, ymm5, ymm28
vpaddq ymm5, ymm4, ymm27
vpaddq ymm6, ymm3, ymm26
vpaddq ymm7, ymm2, ymm25
vpaddq ymm8, ymm1, ymm24
vpaddq ymm9, ymm0, ymm23
vpaddq ymm27, ymm21, ymm22
vmovdqu64 ymm26, YMMWORD PTR [r10]
vpaddq ymm26, ymm11, ymm26
vmovdqu64 ymm25, YMMWORD PTR [r10+32]
vpaddq ymm25, ymm12, ymm25
vmovdqu64 ymm24, YMMWORD PTR [r10]
vpaddq ymm24, ymm13, ymm24
vmovdqu64 ymm23, YMMWORD PTR [r10+32]
vpaddq ymm23, ymm14, ymm23
vmovdqu64 ymm22, YMMWORD PTR [r10]
vpaddq ymm22, ymm15, ymm22
vmovdqu64 ymm21, YMMWORD PTR [r10]
vpaddq ymm21, ymm16, ymm21
vmovdqu64 ymm16, YMMWORD PTR [r10+32]
vpaddq ymm16, ymm17, ymm16
vmovdqu64 ymm17, YMMWORD PTR [r10]
vpaddq ymm17, ymm18, ymm17
vmovdqu64 ymm18, YMMWORD PTR [r10]
vpaddq ymm18, ymm19, ymm18
vmovdqu64 ymm19, YMMWORD PTR [r10+32]
vpaddq ymm19, ymm20, ymm19
vmovdqu64 ymm20, YMMWORD PTR [rdi+4736]
vmovdqu64 ymm15, YMMWORD PTR [r10]
vpaddq ymm15, ymm20, ymm15
vmovdqu64 ymm20, YMMWORD PTR [r10+96]
vpandq ymm20, ymm26, ymm20
vmovdqu64 ymm14, YMMWORD PTR [r10+64]
vpandq ymm14, ymm25, ymm14
vmovdqu64 ymm13, YMMWORD PTR [r10+96]
vpandq ymm13, ymm24, ymm13
vmovdqu64 ymm12, YMMWORD PTR [r10+64]
vpandq ymm12, ymm23, ymm12
vmovdqu64 ymm11, YMMWORD PTR [r10+64]
vpandq ymm11, ymm22, ymm11
vmovdqu64 ymm4, YMMWORD PTR [r10+96]
vpandq ymm4, ymm21, ymm4
vmovdqu64 ymm3, YMMWORD PTR [r10+64]
vpandq ymm3, ymm16, ymm3
vmovdqu64 ymm2, YMMWORD PTR [r10+64]
vpandq ymm2, ymm17, ymm2
vmovdqu64 ymm1, YMMWORD PTR [r10+96]
vpandq ymm1, ymm18, ymm1
vmovdqu64 ymm0, YMMWORD PTR [r10+64]
vpandq ymm0, ymm19, ymm0
vmovdqu64 YMMWORD PTR [rdi+4768], ymm27
vmovdqu64 ymm27, YMMWORD PTR [r10+64]
vpandq ymm27, ymm15, ymm27
vpsrlq ymm26, ymm26, 48
vpsrlq ymm25, ymm25, 47
vpsrlq ymm24, ymm24, 48
vpsrlq ymm23, ymm23, 47
vpsrlq ymm22, ymm22, 47
vpsrlq ymm21, ymm21, 48
vpsrlq ymm16, ymm16, 47
vpsrlq ymm17, ymm17, 47
vpsrlq ymm18, ymm18, 48
vpsrlq ymm19, ymm19, 47
vpsrlq ymm15, ymm15, 47
vpaddq ymm20, ymm20, ymm15
vpaddq ymm26, ymm14, ymm26
vpaddq ymm13, ymm13, ymm25
vpaddq ymm14, ymm12, ymm24
vpaddq ymm15, ymm11, ymm23
vpaddq ymm25, ymm4, ymm22
vpaddq ymm24, ymm3, ymm21
vpaddq ymm23, ymm2, ymm16
vpaddq ymm22, ymm1, ymm17
vpaddq ymm21, ymm0, ymm18
vpaddq ymm27, ymm27, ymm19
vmovdqu64 ymm19, YMMWORD PTR [rdi+4768]
vmovdqa64 ymm0, ymm10
vmovdqa64 ymm1, ymm31
vmovdqa64 ymm2, ymm30
vmovdqa64 ymm3, ymm29
vmovdqa64 ymm4, ymm28
vmovdqa64 ymm10, ymm19
vmovdqa64 ymm11, ymm20
vmovdqa64 ymm12, ymm26
vmovdqa64 ymm16, ymm25
vmovdqa64 ymm17, ymm24
vmovdqa64 ymm18, ymm23
vmovdqa64 ymm19, ymm22
vmovdqa64 ymm20, ymm21
vmovdqa64 ymm21, ymm27
push r10
sub rsp, 1024
lea r10, [rip + {K}]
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
vmovdqu64 YMMWORD PTR [rsp+0], ymm13
vpxorq ymm13, ymm13, ymm13
vpmadd52huq ymm13, ymm12, ymm11
vpmadd52luq ymm19, ymm12, ymm26
vmovdqu64 YMMWORD PTR [rsp+32], ymm21
vpxorq ymm21, ymm21, ymm21
vpmadd52huq ymm21, ymm12, ymm26
vpaddq ymm12, ymm9, ymm5
vmovdqu64 YMMWORD PTR [rsp+64], ymm3
vpsubq ymm3, ymm31, ymm28
vpmadd52luq ymm15, ymm12, ymm3
vmovdqu64 YMMWORD PTR [rsp+96], ymm2
vpxorq ymm2, ymm2, ymm2
vpmadd52huq ymm2, ymm12, ymm3
vmovdqu64 YMMWORD PTR [rsp+128], ymm12
vpaddq ymm12, ymm6, ymm6
vmovdqu64 YMMWORD PTR [rsp+160], ymm6
vpaddq ymm6, ymm8, ymm12
vmovdqu64 YMMWORD PTR [rsp+192], ymm25
vpsubq ymm25, ymm28, ymm22
vpmadd52luq ymm19, ymm6, ymm25
vpmadd52huq ymm21, ymm6, ymm25
vpmadd52luq ymm18, ymm6, ymm11
vmovdqu64 YMMWORD PTR [rsp+224], ymm28
vpxorq ymm28, ymm28, ymm28
vpmadd52huq ymm28, ymm6, ymm11
vpaddq ymm1, ymm1, ymm8
vpmadd52luq ymm16, ymm1, ymm3
vmovdqu64 YMMWORD PTR [rsp+256], ymm6
vpxorq ymm6, ymm6, ymm6
vpmadd52huq ymm6, ymm1, ymm3
vmovdqu64 YMMWORD PTR [rsp+288], ymm22
vpsubq ymm22, ymm30, ymm27
vpmadd52luq ymm15, ymm1, ymm22
vpmadd52huq ymm2, ymm1, ymm22
vpaddq ymm9, ymm9, ymm9
vmovdqu64 YMMWORD PTR [rsp+320], ymm27
vpaddq ymm27, ymm0, ymm9
vpmadd52luq ymm20, ymm27, ymm25
vpmadd52huq ymm13, ymm27, ymm25
vpmadd52luq ymm19, ymm27, ymm11
vpmadd52huq ymm21, ymm27, ymm11
vpmadd52luq ymm18, ymm27, ymm26
vpmadd52huq ymm28, ymm27, ymm26
vpaddq ymm27, ymm4, ymm0
vpmadd52luq ymm17, ymm27, ymm3
vmovdqu64 YMMWORD PTR [rsp+352], ymm1
vpxorq ymm1, ymm1, ymm1
vpmadd52huq ymm1, ymm27, ymm3
vpmadd52luq ymm16, ymm27, ymm22
vpmadd52huq ymm6, ymm27, ymm22
vpsubq ymm3, ymm29, ymm26
vpmadd52luq ymm15, ymm27, ymm3
vpmadd52huq ymm2, ymm27, ymm3
vpaddq ymm4, ymm4, ymm4
vmovdqu64 YMMWORD PTR [rsp+384], ymm27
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
vmovdqu64 YMMWORD PTR [rsp+416], ymm9
vpaddq ymm9, ymm10, ymm12
vpmadd52luq ymm17, ymm9, ymm3
vpmadd52huq ymm1, ymm9, ymm3
vpsubq ymm3, ymm29, ymm23
vmovdqu64 YMMWORD PTR [rsp+448], ymm29
vpsubq ymm29, ymm3, ymm26
vmovdqu64 YMMWORD PTR [rsp+480], ymm26
vmovdqa64 ymm26, ymm20
vpmadd52luq ymm26, ymm12, ymm29
vmovdqu64 YMMWORD PTR [rsp+512], ymm9
vmovdqa64 ymm9, ymm13
vpmadd52huq ymm9, ymm12, ymm29
vpsubq ymm12, ymm30, ymm24
vpsubq ymm11, ymm12, ymm11
vpmadd52luq ymm26, ymm14, ymm11
vpmadd52huq ymm9, ymm14, ymm11
vmovdqu64 YMMWORD PTR [rsp+544], ymm30
vmovdqa64 ymm30, ymm19
vpmadd52luq ymm30, ymm14, ymm29
vmovdqu64 YMMWORD PTR [rsp+576], ymm27
vmovdqa64 ymm27, ymm21
vpmadd52huq ymm27, ymm14, ymm29
vmovdqu64 ymm14, YMMWORD PTR [rsp+192]
vmovdqu64 YMMWORD PTR [rsp+608], ymm4
vpsubq ymm4, ymm31, ymm14
vpsubq ymm25, ymm4, ymm25
vpmadd52luq ymm26, ymm0, ymm25
vpmadd52huq ymm9, ymm0, ymm25
vpmadd52luq ymm30, ymm0, ymm11
vpmadd52huq ymm27, ymm0, ymm11
vmovdqu64 YMMWORD PTR [rsp+640], ymm31
vmovdqa64 ymm31, ymm18
vpmadd52luq ymm31, ymm0, ymm29
vmovdqu64 YMMWORD PTR [rsp+672], ymm22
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
vmovdqu64 ymm6, YMMWORD PTR [rsp+160]
vmovdqu64 ymm2, YMMWORD PTR [rsp+96]
vpaddq ymm6, ymm6, ymm2
vpaddq ymm1, ymm6, ymm6
vpmadd52luq ymm26, ymm1, ymm23
vpmadd52huq ymm9, ymm1, ymm23
vmovdqu64 YMMWORD PTR [rsp+160], ymm25
vpaddq ymm25, ymm2, ymm0
vpmadd52luq ymm20, ymm25, ymm4
vpmadd52huq ymm13, ymm25, ymm4
vpmadd52luq ymm19, ymm25, ymm12
vpmadd52huq ymm21, ymm25, ymm12
vpmadd52luq ymm18, ymm25, ymm3
vpmadd52huq ymm28, ymm25, ymm3
vmovdqu64 ymm25, YMMWORD PTR [rsp+64]
vpaddq ymm25, ymm25, ymm10
vmovdqu64 YMMWORD PTR [rsp+64], ymm29
vpaddq ymm29, ymm25, ymm25
vmovdqu64 YMMWORD PTR [rsp+704], ymm6
vmovdqu64 ymm6, YMMWORD PTR [rsp+32]
vmovdqu64 YMMWORD PTR [rsp+736], ymm16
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
vmovdqu64 ymm0, YMMWORD PTR [rsp+288]
vmovdqu64 YMMWORD PTR [rsp+768], ymm17
vpsubq ymm17, ymm14, ymm0
vpmadd52luq ymm26, ymm10, ymm17
vpmadd52huq ymm9, ymm10, ymm17
vpmadd52luq ymm30, ymm10, ymm16
vpmadd52huq ymm27, ymm10, ymm16
vpmadd52luq ymm31, ymm10, ymm23
vpmadd52huq ymm22, ymm10, ymm23
vpmadd52luq ymm20, ymm12, YMMWORD PTR [rsp+672]
vpmadd52huq ymm13, ymm12, YMMWORD PTR [rsp+672]
vpmadd52luq ymm19, ymm3, YMMWORD PTR [rsp+672]
vpmadd52huq ymm21, ymm3, YMMWORD PTR [rsp+672]
vmovdqu64 ymm12, YMMWORD PTR [rsp+608]
vpaddq ymm12, ymm8, ymm12
vpmadd52luq ymm30, ymm12, ymm17
vpmadd52huq ymm27, ymm12, ymm17
vpmadd52luq ymm31, ymm12, ymm16
vpmadd52huq ymm22, ymm12, ymm16
vpaddq ymm16, ymm7, ymm5
vpmadd52luq ymm18, ymm16, ymm4
vpmadd52huq ymm28, ymm16, ymm4
vmovdqu64 ymm16, YMMWORD PTR [rsp+0]
vpaddq ymm16, ymm5, ymm16
vpmadd52luq ymm31, ymm16, ymm17
vpmadd52huq ymm22, ymm16, ymm17
vpmadd52luq ymm20, ymm3, YMMWORD PTR [rsp+256]
vpmadd52huq ymm13, ymm3, YMMWORD PTR [rsp+256]
vmovdqu64 ymm17, YMMWORD PTR [r10+384]
vmovdqu64 ymm8, YMMWORD PTR [r10+384]
vpsubq ymm18, ymm18, ymm31
vpsubq ymm28, ymm28, ymm22
vmovdqu64 ymm7, YMMWORD PTR [r10+416]
vpaddq ymm7, ymm18, ymm7
vmovdqu64 ymm18, YMMWORD PTR [rsp+576]
vpaddq ymm5, ymm18, ymm16
vpmadd52luq ymm7, ymm5, ymm14
vpmadd52huq ymm28, ymm5, ymm14
vmovdqu64 ymm4, YMMWORD PTR [rsp+512]
vpaddq ymm3, ymm4, ymm12
vpmadd52luq ymm7, ymm3, ymm24
vpmadd52huq ymm28, ymm3, ymm24
vmovdqu64 YMMWORD PTR [rsp+256], ymm22
vmovdqu64 ymm22, YMMWORD PTR [rsp+416]
vpaddq ymm22, ymm2, ymm22
vpaddq ymm2, ymm22, ymm10
vpmadd52luq ymm7, ymm2, ymm23
vpmadd52huq ymm28, ymm2, ymm23
vpaddq ymm12, ymm12, ymm1
vmovdqa64 ymm1, ymm30
vpmadd52luq ymm1, ymm12, ymm0
vmovdqu64 YMMWORD PTR [rsp+416], ymm7
vmovdqa64 ymm7, ymm27
vpmadd52huq ymm7, ymm12, ymm0
vmovdqu64 YMMWORD PTR [rsp+96], ymm28
vmovdqu64 ymm28, YMMWORD PTR [rsp+128]
vmovdqu64 YMMWORD PTR [rsp+0], ymm31
vpaddq ymm31, ymm28, ymm28
vpaddq ymm31, ymm10, ymm31
vpmadd52luq ymm1, ymm31, ymm6
vpmadd52huq ymm7, ymm31, ymm6
vpaddq ymm28, ymm28, ymm18
vpmadd52luq ymm15, ymm28, YMMWORD PTR [rsp+224]
vpmadd52huq ymm11, ymm28, YMMWORD PTR [rsp+224]
vmovdqu64 ymm18, YMMWORD PTR [rsp+352]
vpaddq ymm10, ymm18, ymm4
vpmadd52luq ymm15, ymm10, YMMWORD PTR [rsp+320]
vpmadd52huq ymm11, ymm10, YMMWORD PTR [rsp+320]
vmovdqu64 ymm4, YMMWORD PTR [rsp+384]
vpaddq ymm22, ymm4, ymm22
vpmadd52luq ymm15, ymm22, YMMWORD PTR [rsp+480]
vpmadd52huq ymm11, ymm22, YMMWORD PTR [rsp+480]
vpsubq ymm30, ymm19, ymm30
vpsubq ymm27, ymm21, ymm27
vmovdqu64 YMMWORD PTR [rsp+512], ymm15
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
vmovdqu64 ymm19, YMMWORD PTR [rsp+768]
vpsubq ymm25, ymm25, ymm19
vmovdqu64 ymm18, YMMWORD PTR [rsp+736]
vpsubq ymm21, ymm21, ymm18
vpmadd52luq ymm19, ymm10, YMMWORD PTR [rsp+224]
vpmadd52huq ymm18, ymm10, YMMWORD PTR [rsp+224]
vpmadd52luq ymm19, ymm22, YMMWORD PTR [rsp+320]
vpmadd52huq ymm18, ymm22, YMMWORD PTR [rsp+320]
vpmadd52luq ymm19, ymm5, YMMWORD PTR [rsp+480]
vpmadd52huq ymm18, ymm5, YMMWORD PTR [rsp+480]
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
vpmadd52luq ymm25, ymm31, YMMWORD PTR [rsp+640]
vpmadd52huq ymm21, ymm31, YMMWORD PTR [rsp+640]
vmovdqu64 ymm31, YMMWORD PTR [rsp+704]
vpaddq ymm31, ymm31, ymm4
vpmadd52luq ymm25, ymm31, YMMWORD PTR [rsp+544]
vpmadd52huq ymm21, ymm31, YMMWORD PTR [rsp+544]
vpmadd52luq ymm25, ymm28, YMMWORD PTR [rsp+448]
vpmadd52huq ymm21, ymm28, YMMWORD PTR [rsp+448]
vpsubq ymm26, ymm17, ymm20
vpxorq ymm24, ymm24, ymm24
vpsubq ymm24, ymm24, ymm13
vmovdqu64 ymm23, YMMWORD PTR [rsp+64]
vpsubq ymm26, ymm26, ymm23
vmovdqu64 ymm20, YMMWORD PTR [rsp+160]
vpsubq ymm24, ymm24, ymm20
vpmadd52luq ymm23, ymm22, YMMWORD PTR [rsp+224]
vpmadd52huq ymm20, ymm22, YMMWORD PTR [rsp+224]
vpmadd52luq ymm23, ymm5, YMMWORD PTR [rsp+320]
vpmadd52huq ymm20, ymm5, YMMWORD PTR [rsp+320]
vpmadd52luq ymm23, ymm3, YMMWORD PTR [rsp+480]
vpmadd52huq ymm20, ymm3, YMMWORD PTR [rsp+480]
vmovdqu64 ymm22, YMMWORD PTR [rsp+0]
vpmadd52luq ymm22, ymm30, ymm0
vmovdqu64 ymm17, YMMWORD PTR [rsp+256]
vpmadd52huq ymm17, ymm30, ymm0
vpmadd52luq ymm22, ymm12, ymm6
vpmadd52huq ymm17, ymm12, ymm6
vpmadd52luq ymm26, ymm31, YMMWORD PTR [rsp+640]
vpmadd52huq ymm24, ymm31, YMMWORD PTR [rsp+640]
vpmadd52luq ymm26, ymm28, YMMWORD PTR [rsp+544]
vpmadd52huq ymm24, ymm28, YMMWORD PTR [rsp+544]
vpmadd52luq ymm26, ymm10, YMMWORD PTR [rsp+448]
vpmadd52huq ymm24, ymm10, YMMWORD PTR [rsp+448]
vpsllq ymm31, ymm27, 5
vpaddq ymm31, ymm29, ymm31
vmovdqu64 ymm30, YMMWORD PTR [rsp+96]
vpsllq ymm30, ymm30, 5
vpaddq ymm30, ymm1, ymm30
vpsllq ymm29, ymm20, 5
vpaddq ymm29, ymm22, ymm29
vpsllq ymm28, ymm18, 5
vpaddq ymm28, ymm8, ymm28
vpsllq ymm27, ymm11, 5
vpaddq ymm27, ymm15, ymm27
vpsllq ymm24, ymm24, 5
vmovdqu64 ymm22, YMMWORD PTR [rsp+416]
vpaddq ymm24, ymm22, ymm24
vpsllq ymm22, ymm21, 5
vpaddq ymm23, ymm23, ymm22
vpsllq ymm22, ymm16, 4
vpaddq ymm22, ymm19, ymm22
vpsllq ymm21, ymm7, 4
vmovdqu64 ymm20, YMMWORD PTR [rsp+512]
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
add rsp, 1024
pop r10
ret"#,
        K = sym VG_P521_KAR,
    )
}
