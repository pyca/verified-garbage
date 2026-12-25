//! Prototype, unproven.
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn m576() { core::arch::naked_asm!(r#"	mov r11, rdx
	lea r9, [rip + {VG_MLDSA_ZETAS_AVX512}]
	vmovdqu32 zmm15, ZMMWORD PTR [r9]
	lea rax, [rip + {VG_MLDSA_UNPACK_AVX512}]
	vmovdqu32 zmm16, ZMMWORD PTR [rax+0]
	vmovdqu32 zmm17, ZMMWORD PTR [rax+64]
	mov eax, 131072
	vpbroadcastd zmm18, eax
	vmovdqu32 ymm0, YMMWORD PTR [rsi+0]
	vmovdqu32 ymm1, YMMWORD PTR [rsi+36]
	vmovdqu32 ymm2, YMMWORD PTR [rsi+72]
	vmovdqu32 ymm3, YMMWORD PTR [rsi+108]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rsi+4], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rsi+40], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rsi+76], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rsi+112], 1
	vpermw zmm0, zmm16, zmm0
	vpermw zmm1, zmm16, zmm1
	vpermw zmm2, zmm16, zmm2
	vpermw zmm3, zmm16, zmm3
	vpmulld zmm0, zmm0, zmm17
	vpmulld zmm1, zmm1, zmm17
	vpmulld zmm2, zmm2, zmm17
	vpmulld zmm3, zmm3, zmm17
	vpsrld zmm0, zmm0, 14
	vpsrld zmm1, zmm1, 14
	vpsrld zmm2, zmm2, 14
	vpsrld zmm3, zmm3, 14
	vpsubd zmm0, zmm18, zmm0
	vpsubd zmm1, zmm18, zmm1
	vpsubd zmm2, zmm18, zmm2
	vpsubd zmm3, zmm18, zmm3
	vpaddd zmm5, zmm0, zmm15
	vpaddd zmm6, zmm1, zmm15
	vpaddd zmm7, zmm2, zmm15
	vpaddd zmm8, zmm3, zmm15
	vpminud zmm5, zmm0, zmm5
	vpminud zmm6, zmm1, zmm6
	vpminud zmm7, zmm2, zmm7
	vpminud zmm8, zmm3, zmm8
	vmovdqu32 ZMMWORD PTR [r11+0], zmm5
	vmovdqu32 ZMMWORD PTR [r11+64], zmm6
	vmovdqu32 ZMMWORD PTR [r11+128], zmm7
	vmovdqu32 ZMMWORD PTR [r11+192], zmm8
	vmovdqu32 ymm4, YMMWORD PTR [rsi+144]
	vmovdqu32 ymm12, YMMWORD PTR [rsi+180]
	vmovdqu32 ymm13, YMMWORD PTR [rsi+216]
	vmovdqu32 ymm14, YMMWORD PTR [rsi+252]
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rsi+148], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [rsi+184], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [rsi+220], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [rsi+256], 1
	vpermw zmm4, zmm16, zmm4
	vpermw zmm12, zmm16, zmm12
	vpermw zmm13, zmm16, zmm13
	vpermw zmm14, zmm16, zmm14
	vpmulld zmm4, zmm4, zmm17
	vpmulld zmm12, zmm12, zmm17
	vpmulld zmm13, zmm13, zmm17
	vpmulld zmm14, zmm14, zmm17
	vpsrld zmm4, zmm4, 14
	vpsrld zmm12, zmm12, 14
	vpsrld zmm13, zmm13, 14
	vpsrld zmm14, zmm14, 14
	vpsubd zmm4, zmm18, zmm4
	vpsubd zmm12, zmm18, zmm12
	vpsubd zmm13, zmm18, zmm13
	vpsubd zmm14, zmm18, zmm14
	vpaddd zmm9, zmm4, zmm15
	vpaddd zmm10, zmm12, zmm15
	vpaddd zmm11, zmm13, zmm15
	vpaddd zmm27, zmm14, zmm15
	vpminud zmm9, zmm4, zmm9
	vpminud zmm10, zmm12, zmm10
	vpminud zmm11, zmm13, zmm11
	vpminud zmm27, zmm14, zmm27
	vmovdqu32 ZMMWORD PTR [r11+256], zmm9
	vmovdqu32 ZMMWORD PTR [r11+320], zmm10
	vmovdqu32 ZMMWORD PTR [r11+384], zmm11
	vmovdqu32 ZMMWORD PTR [r11+448], zmm27
	vmovdqu32 ymm19, YMMWORD PTR [rsi+288]
	vmovdqu32 ymm20, YMMWORD PTR [rsi+324]
	vmovdqu32 ymm21, YMMWORD PTR [rsi+360]
	vmovdqu32 ymm22, YMMWORD PTR [rsi+396]
	vinserti64x4 zmm19, zmm19, YMMWORD PTR [rsi+292], 1
	vinserti64x4 zmm20, zmm20, YMMWORD PTR [rsi+328], 1
	vinserti64x4 zmm21, zmm21, YMMWORD PTR [rsi+364], 1
	vinserti64x4 zmm22, zmm22, YMMWORD PTR [rsi+400], 1
	vpermw zmm19, zmm16, zmm19
	vpermw zmm20, zmm16, zmm20
	vpermw zmm21, zmm16, zmm21
	vpermw zmm22, zmm16, zmm22
	vpmulld zmm19, zmm19, zmm17
	vpmulld zmm20, zmm20, zmm17
	vpmulld zmm21, zmm21, zmm17
	vpmulld zmm22, zmm22, zmm17
	vpsrld zmm19, zmm19, 14
	vpsrld zmm20, zmm20, 14
	vpsrld zmm21, zmm21, 14
	vpsrld zmm22, zmm22, 14
	vpsubd zmm19, zmm18, zmm19
	vpsubd zmm20, zmm18, zmm20
	vpsubd zmm21, zmm18, zmm21
	vpsubd zmm22, zmm18, zmm22
	vpaddd zmm28, zmm19, zmm15
	vpaddd zmm29, zmm20, zmm15
	vpaddd zmm30, zmm21, zmm15
	vpaddd zmm31, zmm22, zmm15
	vpminud zmm28, zmm19, zmm28
	vpminud zmm29, zmm20, zmm29
	vpminud zmm30, zmm21, zmm30
	vpminud zmm31, zmm22, zmm31
	vmovdqu32 ZMMWORD PTR [r11+512], zmm28
	vmovdqu32 ZMMWORD PTR [r11+576], zmm29
	vmovdqu32 ZMMWORD PTR [r11+640], zmm30
	vmovdqu32 ZMMWORD PTR [r11+704], zmm31
	vmovdqu32 ymm23, YMMWORD PTR [rsi+432]
	vmovdqu32 ymm24, YMMWORD PTR [rsi+468]
	vmovdqu32 ymm25, YMMWORD PTR [rsi+504]
	vmovdqu32 ymm26, YMMWORD PTR [rsi+540]
	vinserti64x4 zmm23, zmm23, YMMWORD PTR [rsi+436], 1
	vinserti64x4 zmm24, zmm24, YMMWORD PTR [rsi+472], 1
	vinserti64x4 zmm25, zmm25, YMMWORD PTR [rsi+508], 1
	vinserti64x4 zmm26, zmm26, YMMWORD PTR [rsi+544], 1
	vpermw zmm23, zmm16, zmm23
	vpermw zmm24, zmm16, zmm24
	vpermw zmm25, zmm16, zmm25
	vpermw zmm26, zmm16, zmm26
	vpmulld zmm23, zmm23, zmm17
	vpmulld zmm24, zmm24, zmm17
	vpmulld zmm25, zmm25, zmm17
	vpmulld zmm26, zmm26, zmm17
	vpsrld zmm23, zmm23, 14
	vpsrld zmm24, zmm24, 14
	vpsrld zmm25, zmm25, 14
	vpsrld zmm26, zmm26, 14
	vpsubd zmm23, zmm18, zmm23
	vpsubd zmm24, zmm18, zmm24
	vpsubd zmm25, zmm18, zmm25
	vpsubd zmm26, zmm18, zmm26
	vpaddd zmm5, zmm23, zmm15
	vpaddd zmm6, zmm24, zmm15
	vpaddd zmm7, zmm25, zmm15
	vpaddd zmm8, zmm26, zmm15
	vpminud zmm5, zmm23, zmm5
	vpminud zmm6, zmm24, zmm6
	vpminud zmm7, zmm25, zmm7
	vpminud zmm8, zmm26, zmm8
	vmovdqu32 ZMMWORD PTR [r11+768], zmm5
	vmovdqu32 ZMMWORD PTR [r11+832], zmm6
	vmovdqu32 ZMMWORD PTR [r11+896], zmm7
	vmovdqu32 ZMMWORD PTR [r11+960], zmm8
	jmp {core}"#, VG_MLDSA_UNPACK_AVX512 = sym crate::consts::VG_MLDSA_UNPACK_AVX512, VG_MLDSA_ZETAS_AVX512 = sym crate::consts::VG_MLDSA_ZETAS_AVX512, core = sym vg_mldsa_ntt_core) }
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn m640() { core::arch::naked_asm!(r#"	mov r11, rdx
	lea r9, [rip + {VG_MLDSA_ZETAS_AVX512}]
	vmovdqu32 zmm15, ZMMWORD PTR [r9]
	lea rax, [rip + {VG_MLDSA_UNPACK_AVX512}]
	vmovdqu32 zmm16, ZMMWORD PTR [rax+128]
	vmovdqu32 zmm17, ZMMWORD PTR [rax+192]
	mov eax, 524288
	vpbroadcastd zmm18, eax
	vmovdqu32 ymm0, YMMWORD PTR [rsi+0]
	vmovdqu32 ymm1, YMMWORD PTR [rsi+40]
	vmovdqu32 ymm2, YMMWORD PTR [rsi+80]
	vmovdqu32 ymm3, YMMWORD PTR [rsi+120]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rsi+8], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rsi+48], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rsi+88], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rsi+128], 1
	vpermw zmm0, zmm16, zmm0
	vpermw zmm1, zmm16, zmm1
	vpermw zmm2, zmm16, zmm2
	vpermw zmm3, zmm16, zmm3
	vpmulld zmm0, zmm0, zmm17
	vpmulld zmm1, zmm1, zmm17
	vpmulld zmm2, zmm2, zmm17
	vpmulld zmm3, zmm3, zmm17
	vpsrld zmm0, zmm0, 12
	vpsrld zmm1, zmm1, 12
	vpsrld zmm2, zmm2, 12
	vpsrld zmm3, zmm3, 12
	vpsubd zmm0, zmm18, zmm0
	vpsubd zmm1, zmm18, zmm1
	vpsubd zmm2, zmm18, zmm2
	vpsubd zmm3, zmm18, zmm3
	vpaddd zmm5, zmm0, zmm15
	vpaddd zmm6, zmm1, zmm15
	vpaddd zmm7, zmm2, zmm15
	vpaddd zmm8, zmm3, zmm15
	vpminud zmm5, zmm0, zmm5
	vpminud zmm6, zmm1, zmm6
	vpminud zmm7, zmm2, zmm7
	vpminud zmm8, zmm3, zmm8
	vmovdqu32 ZMMWORD PTR [r11+0], zmm5
	vmovdqu32 ZMMWORD PTR [r11+64], zmm6
	vmovdqu32 ZMMWORD PTR [r11+128], zmm7
	vmovdqu32 ZMMWORD PTR [r11+192], zmm8
	vmovdqu32 ymm4, YMMWORD PTR [rsi+160]
	vmovdqu32 ymm12, YMMWORD PTR [rsi+200]
	vmovdqu32 ymm13, YMMWORD PTR [rsi+240]
	vmovdqu32 ymm14, YMMWORD PTR [rsi+280]
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rsi+168], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [rsi+208], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [rsi+248], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [rsi+288], 1
	vpermw zmm4, zmm16, zmm4
	vpermw zmm12, zmm16, zmm12
	vpermw zmm13, zmm16, zmm13
	vpermw zmm14, zmm16, zmm14
	vpmulld zmm4, zmm4, zmm17
	vpmulld zmm12, zmm12, zmm17
	vpmulld zmm13, zmm13, zmm17
	vpmulld zmm14, zmm14, zmm17
	vpsrld zmm4, zmm4, 12
	vpsrld zmm12, zmm12, 12
	vpsrld zmm13, zmm13, 12
	vpsrld zmm14, zmm14, 12
	vpsubd zmm4, zmm18, zmm4
	vpsubd zmm12, zmm18, zmm12
	vpsubd zmm13, zmm18, zmm13
	vpsubd zmm14, zmm18, zmm14
	vpaddd zmm9, zmm4, zmm15
	vpaddd zmm10, zmm12, zmm15
	vpaddd zmm11, zmm13, zmm15
	vpaddd zmm27, zmm14, zmm15
	vpminud zmm9, zmm4, zmm9
	vpminud zmm10, zmm12, zmm10
	vpminud zmm11, zmm13, zmm11
	vpminud zmm27, zmm14, zmm27
	vmovdqu32 ZMMWORD PTR [r11+256], zmm9
	vmovdqu32 ZMMWORD PTR [r11+320], zmm10
	vmovdqu32 ZMMWORD PTR [r11+384], zmm11
	vmovdqu32 ZMMWORD PTR [r11+448], zmm27
	vmovdqu32 ymm19, YMMWORD PTR [rsi+320]
	vmovdqu32 ymm20, YMMWORD PTR [rsi+360]
	vmovdqu32 ymm21, YMMWORD PTR [rsi+400]
	vmovdqu32 ymm22, YMMWORD PTR [rsi+440]
	vinserti64x4 zmm19, zmm19, YMMWORD PTR [rsi+328], 1
	vinserti64x4 zmm20, zmm20, YMMWORD PTR [rsi+368], 1
	vinserti64x4 zmm21, zmm21, YMMWORD PTR [rsi+408], 1
	vinserti64x4 zmm22, zmm22, YMMWORD PTR [rsi+448], 1
	vpermw zmm19, zmm16, zmm19
	vpermw zmm20, zmm16, zmm20
	vpermw zmm21, zmm16, zmm21
	vpermw zmm22, zmm16, zmm22
	vpmulld zmm19, zmm19, zmm17
	vpmulld zmm20, zmm20, zmm17
	vpmulld zmm21, zmm21, zmm17
	vpmulld zmm22, zmm22, zmm17
	vpsrld zmm19, zmm19, 12
	vpsrld zmm20, zmm20, 12
	vpsrld zmm21, zmm21, 12
	vpsrld zmm22, zmm22, 12
	vpsubd zmm19, zmm18, zmm19
	vpsubd zmm20, zmm18, zmm20
	vpsubd zmm21, zmm18, zmm21
	vpsubd zmm22, zmm18, zmm22
	vpaddd zmm28, zmm19, zmm15
	vpaddd zmm29, zmm20, zmm15
	vpaddd zmm30, zmm21, zmm15
	vpaddd zmm31, zmm22, zmm15
	vpminud zmm28, zmm19, zmm28
	vpminud zmm29, zmm20, zmm29
	vpminud zmm30, zmm21, zmm30
	vpminud zmm31, zmm22, zmm31
	vmovdqu32 ZMMWORD PTR [r11+512], zmm28
	vmovdqu32 ZMMWORD PTR [r11+576], zmm29
	vmovdqu32 ZMMWORD PTR [r11+640], zmm30
	vmovdqu32 ZMMWORD PTR [r11+704], zmm31
	vmovdqu32 ymm23, YMMWORD PTR [rsi+480]
	vmovdqu32 ymm24, YMMWORD PTR [rsi+520]
	vmovdqu32 ymm25, YMMWORD PTR [rsi+560]
	vmovdqu32 ymm26, YMMWORD PTR [rsi+600]
	vinserti64x4 zmm23, zmm23, YMMWORD PTR [rsi+488], 1
	vinserti64x4 zmm24, zmm24, YMMWORD PTR [rsi+528], 1
	vinserti64x4 zmm25, zmm25, YMMWORD PTR [rsi+568], 1
	vinserti64x4 zmm26, zmm26, YMMWORD PTR [rsi+608], 1
	vpermw zmm23, zmm16, zmm23
	vpermw zmm24, zmm16, zmm24
	vpermw zmm25, zmm16, zmm25
	vpermw zmm26, zmm16, zmm26
	vpmulld zmm23, zmm23, zmm17
	vpmulld zmm24, zmm24, zmm17
	vpmulld zmm25, zmm25, zmm17
	vpmulld zmm26, zmm26, zmm17
	vpsrld zmm23, zmm23, 12
	vpsrld zmm24, zmm24, 12
	vpsrld zmm25, zmm25, 12
	vpsrld zmm26, zmm26, 12
	vpsubd zmm23, zmm18, zmm23
	vpsubd zmm24, zmm18, zmm24
	vpsubd zmm25, zmm18, zmm25
	vpsubd zmm26, zmm18, zmm26
	vpaddd zmm5, zmm23, zmm15
	vpaddd zmm6, zmm24, zmm15
	vpaddd zmm7, zmm25, zmm15
	vpaddd zmm8, zmm26, zmm15
	vpminud zmm5, zmm23, zmm5
	vpminud zmm6, zmm24, zmm6
	vpminud zmm7, zmm25, zmm7
	vpminud zmm8, zmm26, zmm8
	vmovdqu32 ZMMWORD PTR [r11+768], zmm5
	vmovdqu32 ZMMWORD PTR [r11+832], zmm6
	vmovdqu32 ZMMWORD PTR [r11+896], zmm7
	vmovdqu32 ZMMWORD PTR [r11+960], zmm8
	jmp {core}"#, VG_MLDSA_UNPACK_AVX512 = sym crate::consts::VG_MLDSA_UNPACK_AVX512, VG_MLDSA_ZETAS_AVX512 = sym crate::consts::VG_MLDSA_ZETAS_AVX512, core = sym vg_mldsa_ntt_core) }
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_mldsa_ntt_core() { core::arch::naked_asm!(r#"	mov eax, 0x5555
	kmovw k1, eax
	vmovdqu32 zmm9, ZMMWORD PTR [r9+64]
	vmovdqu32 zmm5, ZMMWORD PTR [r9+128]
	vmovdqu32 zmm6, ZMMWORD PTR [r9+192]
	vmovdqu32 zmm7, ZMMWORD PTR [r9+256]
	vmovdqu32 zmm8, ZMMWORD PTR [r9+320]
	vmovdqu32 zmm10, ZMMWORD PTR [r9+384]
	vmovdqu32 zmm11, ZMMWORD PTR [r9+448]
	vmovshdup zmm16, zmm26
	vpmuldq zmm17, zmm26, ZMMWORD PTR [r9+704]
	vpmulld zmm26, zmm26, ZMMWORD PTR [r9+640]
	vpmuldq zmm16, zmm16, ZMMWORD PTR [r9+704]
	vmovshdup zmm18, zmm24
	vmovshdup zmm27, zmm25
	vmovshdup zmm28, zmm22
	vpmuldq zmm18, zmm18, ZMMWORD PTR [r9+704]
	vpmuldq zmm27, zmm27, ZMMWORD PTR [r9+704]
	vpmuldq zmm28, zmm28, ZMMWORD PTR [r9+704]
	vpmuldq zmm29, zmm24, ZMMWORD PTR [r9+704]
	vpmulld zmm24, zmm24, ZMMWORD PTR [r9+640]
	vmovshdup zmm16{{k1}}, zmm17
	vpmuldq zmm30, zmm25, ZMMWORD PTR [r9+704]
	vpmulld zmm25, zmm25, ZMMWORD PTR [r9+640]
	vpmulld zmm16, zmm16, zmm15
	vmovshdup zmm18{{k1}}, zmm29
	vpmuldq zmm31, zmm22, ZMMWORD PTR [r9+704]
	vpmulld zmm22, zmm22, ZMMWORD PTR [r9+640]
	vpmulld zmm18, zmm18, zmm15
	vmovshdup zmm27{{k1}}, zmm30
	vmovshdup zmm17, zmm23
	vpmulld zmm27, zmm27, zmm15
	vpmuldq zmm17, zmm17, ZMMWORD PTR [r9+704]
	vmovshdup zmm28{{k1}}, zmm31
	vmovshdup zmm29, zmm20
	vpmulld zmm28, zmm28, zmm15
	vpmuldq zmm29, zmm29, ZMMWORD PTR [r9+704]
	vpsubd zmm16, zmm26, zmm16
	vmovshdup zmm26, zmm21
	vpmuldq zmm26, zmm26, ZMMWORD PTR [r9+704]
	vpsubd zmm18, zmm24, zmm18
	vpaddd zmm24, zmm14, zmm16
	vpsubd zmm16, zmm14, zmm16
	vpaddd zmm14, zmm12, zmm18
	vpsubd zmm18, zmm12, zmm18
	vpsubd zmm27, zmm25, zmm27
	vmovshdup zmm25, zmm24
	vmovshdup zmm12, zmm16
	vpmuldq zmm25, zmm25, ZMMWORD PTR [r9+832]
	vpmuldq zmm12, zmm12, ZMMWORD PTR [r9+960]
	vpsubd zmm28, zmm22, zmm28
	vpmuldq zmm22, zmm24, ZMMWORD PTR [r9+832]
	vpmulld zmm24, zmm24, ZMMWORD PTR [r9+768]
	vmovshdup zmm25{{k1}}, zmm22
	vpmuldq zmm30, zmm16, ZMMWORD PTR [r9+960]
	vpmulld zmm16, zmm16, ZMMWORD PTR [r9+896]
	vpmulld zmm25, zmm25, zmm15
	vmovshdup zmm12{{k1}}, zmm30
	vpaddd zmm31, zmm13, zmm27
	vpsubd zmm27, zmm13, zmm27
	vpmulld zmm12, zmm12, zmm15
	vpaddd zmm13, zmm3, zmm28
	vpsubd zmm28, zmm3, zmm28
	vpmuldq zmm3, zmm23, ZMMWORD PTR [r9+704]
	vpmulld zmm23, zmm23, ZMMWORD PTR [r9+640]
	vpsubd zmm25, zmm24, zmm25
	vpmuldq zmm24, zmm20, ZMMWORD PTR [r9+704]
	vpmulld zmm20, zmm20, ZMMWORD PTR [r9+640]
	vmovshdup zmm17{{k1}}, zmm3
	vmovshdup zmm22, zmm14
	vpmulld zmm17, zmm17, zmm15
	vpmuldq zmm22, zmm22, ZMMWORD PTR [r9+832]
	vpsubd zmm12, zmm16, zmm12
	vmovshdup zmm29{{k1}}, zmm24
	vmovshdup zmm16, zmm18
	vpmuldq zmm30, zmm21, ZMMWORD PTR [r9+704]
	vpmulld zmm29, zmm29, zmm15
	vpmuldq zmm16, zmm16, ZMMWORD PTR [r9+960]
	vpmulld zmm21, zmm21, ZMMWORD PTR [r9+640]
	vmovshdup zmm26{{k1}}, zmm30
	vmovshdup zmm3, zmm31
	vpmulld zmm26, zmm26, zmm15
	vpsubd zmm17, zmm23, zmm17
	vpmuldq zmm3, zmm3, ZMMWORD PTR [r9+832]
	vmovshdup zmm23, zmm27
	vpmuldq zmm23, zmm23, ZMMWORD PTR [r9+960]
	vpsubd zmm29, zmm20, zmm29
	vpaddd zmm20, zmm13, zmm25
	vpsubd zmm25, zmm13, zmm25
	vpaddd zmm13, zmm28, zmm12
	vpsubd zmm12, zmm28, zmm12
	vpmuldq zmm28, zmm14, ZMMWORD PTR [r9+832]
	vpmulld zmm14, zmm14, ZMMWORD PTR [r9+768]
	vpsubd zmm26, zmm21, zmm26
	vpmuldq zmm21, zmm18, ZMMWORD PTR [r9+960]
	vpmulld zmm18, zmm18, ZMMWORD PTR [r9+896]
	vmovshdup zmm22{{k1}}, zmm28
	vpmuldq zmm24, zmm31, ZMMWORD PTR [r9+832]
	vpmulld zmm31, zmm31, ZMMWORD PTR [r9+768]
	vpmulld zmm22, zmm22, zmm15
	vmovshdup zmm16{{k1}}, zmm21
	vpmuldq zmm30, zmm27, ZMMWORD PTR [r9+960]
	vpmulld zmm27, zmm27, ZMMWORD PTR [r9+896]
	vmovshdup zmm3{{k1}}, zmm24
	vpmulld zmm16, zmm16, zmm15
	vpmulld zmm3, zmm3, zmm15
	vmovshdup zmm28, zmm20
	vmovshdup zmm23{{k1}}, zmm30
	vpmuldq zmm28, zmm28, ZMMWORD PTR [r9+1088]
	vmovshdup zmm21, zmm25
	vpmulld zmm23, zmm23, zmm15
	vpmuldq zmm21, zmm21, ZMMWORD PTR [r9+1472]
	vpsubd zmm22, zmm14, zmm22
	vmovshdup zmm14, zmm13
	vpmuldq zmm14, zmm14, ZMMWORD PTR [r9+1856]
	vpsubd zmm16, zmm18, zmm16
	vmovshdup zmm18, zmm12
	vpsubd zmm3, zmm31, zmm3
	vpmuldq zmm31, zmm20, ZMMWORD PTR [r9+1088]
	vpmuldq zmm18, zmm18, ZMMWORD PTR [r9+2240]
	vpmulld zmm20, zmm20, ZMMWORD PTR [r9+1024]
	vpsubd zmm23, zmm27, zmm23
	vpmuldq zmm27, zmm25, ZMMWORD PTR [r9+1472]
	vpmulld zmm25, zmm25, ZMMWORD PTR [r9+1408]
	vmovshdup zmm28{{k1}}, zmm31
	vpmuldq zmm24, zmm13, ZMMWORD PTR [r9+1856]
	vpmulld zmm13, zmm13, ZMMWORD PTR [r9+1792]
	vpmulld zmm28, zmm28, zmm15
	vmovshdup zmm21{{k1}}, zmm27
	vpmuldq zmm30, zmm12, ZMMWORD PTR [r9+2240]
	vpmulld zmm12, zmm12, ZMMWORD PTR [r9+2176]
	vmovshdup zmm14{{k1}}, zmm24
	vpmulld zmm21, zmm21, zmm15
	vpmulld zmm14, zmm14, zmm15
	vmovshdup zmm31, zmm19
	vmovshdup zmm18{{k1}}, zmm30
	vpmuldq zmm31, zmm31, ZMMWORD PTR [r9+704]
	vpaddd zmm27, zmm4, zmm17
	vpsubd zmm17, zmm4, zmm17
	vpmulld zmm18, zmm18, zmm15
	vpsubd zmm28, zmm20, zmm28
	vpaddd zmm20, zmm1, zmm29
	vpsubd zmm29, zmm1, zmm29
	vpaddd zmm1, zmm2, zmm26
	vpsubd zmm26, zmm2, zmm26
	vpmuldq zmm2, zmm19, ZMMWORD PTR [r9+704]
	vpmulld zmm19, zmm19, ZMMWORD PTR [r9+640]
	vmovshdup zmm4, zmm27
	vpsubd zmm21, zmm25, zmm21
	vmovshdup zmm25, zmm17
	vpsubd zmm14, zmm13, zmm14
	vpmuldq zmm4, zmm4, ZMMWORD PTR [r9+832]
	vpmuldq zmm25, zmm25, ZMMWORD PTR [r9+960]
	vpaddd zmm13, zmm20, zmm22
	vpsubd zmm22, zmm20, zmm22
	vmovshdup zmm31{{k1}}, zmm2
	vpaddd zmm20, zmm29, zmm16
	vpsubd zmm16, zmm29, zmm16
	vpmulld zmm31, zmm31, zmm15
	vpsubd zmm18, zmm12, zmm18
	vpaddd zmm12, zmm1, zmm3
	vpsubd zmm3, zmm1, zmm3
	vpaddd zmm1, zmm26, zmm23
	vpsubd zmm23, zmm26, zmm23
	vpmuldq zmm26, zmm27, ZMMWORD PTR [r9+832]
	vpmulld zmm27, zmm27, ZMMWORD PTR [r9+768]
	vpmuldq zmm29, zmm17, ZMMWORD PTR [r9+960]
	vpmulld zmm17, zmm17, ZMMWORD PTR [r9+896]
	vmovshdup zmm24, zmm12
	vpmuldq zmm24, zmm24, ZMMWORD PTR [r9+1088]
	vmovshdup zmm4{{k1}}, zmm26
	vpaddd zmm30, zmm13, zmm28
	vpsubd zmm28, zmm13, zmm28
	vmovshdup zmm25{{k1}}, zmm29
	vpsubd zmm31, zmm19, zmm31
	vmovshdup zmm19, zmm3
	vpmulld zmm4, zmm4, zmm15
	vpmuldq zmm19, zmm19, ZMMWORD PTR [r9+1472]
	vpmulld zmm25, zmm25, zmm15
	vpaddd zmm13, zmm22, zmm21
	vpsubd zmm21, zmm22, zmm21
	vmovshdup zmm22, zmm1
	vpaddd zmm2, zmm20, zmm14
	vpsubd zmm14, zmm20, zmm14
	vpmuldq zmm22, zmm22, ZMMWORD PTR [r9+1856]
	vmovshdup zmm20, zmm23
	vpmuldq zmm20, zmm20, ZMMWORD PTR [r9+2240]
	vpsubd zmm4, zmm27, zmm4
	vpaddd zmm27, zmm16, zmm18
	vpsubd zmm18, zmm16, zmm18
	vpsubd zmm25, zmm17, zmm25
	vpmuldq zmm17, zmm12, ZMMWORD PTR [r9+1088]
	vpmulld zmm12, zmm12, ZMMWORD PTR [r9+1024]
	vmovshdup zmm16, zmm30
	vpmuldq zmm16, zmm16, ZMMWORD PTR [r9+1216]
	vmovshdup zmm24{{k1}}, zmm17
	vmovshdup zmm26, zmm28
	vpmulld zmm24, zmm24, zmm15
	vpmuldq zmm26, zmm26, ZMMWORD PTR [r9+1344]
	vpsubd zmm24, zmm12, zmm24
	vpmuldq zmm12, zmm3, ZMMWORD PTR [r9+1472]
	vpmulld zmm3, zmm3, ZMMWORD PTR [r9+1408]
	vmovshdup zmm19{{k1}}, zmm12
	vmovshdup zmm29, zmm13
	vpmulld zmm19, zmm19, zmm15
	vpmuldq zmm29, zmm29, ZMMWORD PTR [r9+1600]
	vpsubd zmm19, zmm3, zmm19
	vmovshdup zmm3, zmm21
	vpmuldq zmm3, zmm3, ZMMWORD PTR [r9+1728]
	vpaddd zmm17, zmm0, zmm31
	vpsubd zmm31, zmm0, zmm31
	vpaddd zmm0, zmm17, zmm4
	vpsubd zmm4, zmm17, zmm4
	vpaddd zmm17, zmm31, zmm25
	vpsubd zmm25, zmm31, zmm25
	vpaddd zmm31, zmm0, zmm24
	vpsubd zmm24, zmm0, zmm24
	vpmuldq zmm0, zmm30, ZMMWORD PTR [r9+1216]
	vmovshdup zmm16{{k1}}, zmm0
	vpmulld zmm30, zmm30, ZMMWORD PTR [r9+1152]
	vpmulld zmm16, zmm16, zmm15
	vpsubd zmm16, zmm30, zmm16
	vpmuldq zmm30, zmm1, ZMMWORD PTR [r9+1856]
	vpmulld zmm1, zmm1, ZMMWORD PTR [r9+1792]
	vmovshdup zmm22{{k1}}, zmm30
	vmovshdup zmm12, zmm2
	vpmulld zmm22, zmm22, zmm15
	vpmuldq zmm12, zmm12, ZMMWORD PTR [r9+1984]
	vpsubd zmm22, zmm1, zmm22
	vmovshdup zmm1, zmm14
	vpmuldq zmm1, zmm1, ZMMWORD PTR [r9+2112]
	vpaddd zmm0, zmm31, zmm16
	vpsubd zmm16, zmm31, zmm16
	vpmuldq zmm31, zmm28, ZMMWORD PTR [r9+1344]
	vmovshdup zmm26{{k1}}, zmm31
	vpmulld zmm28, zmm28, ZMMWORD PTR [r9+1280]
	vpmulld zmm26, zmm26, zmm15
	vpsubd zmm26, zmm28, zmm26
	vpmuldq zmm28, zmm23, ZMMWORD PTR [r9+2240]
	vpmulld zmm23, zmm23, ZMMWORD PTR [r9+2176]
	vmovshdup zmm20{{k1}}, zmm28
	vmovshdup zmm30, zmm27
	vpmulld zmm20, zmm20, zmm15
	vpmuldq zmm30, zmm30, ZMMWORD PTR [r9+2368]
	vpsubd zmm20, zmm23, zmm20
	vmovshdup zmm23, zmm18
	vpmuldq zmm23, zmm23, ZMMWORD PTR [r9+2496]
	vpaddd zmm31, zmm24, zmm26
	vpsubd zmm26, zmm24, zmm26
	vpaddd zmm24, zmm4, zmm19
	vpsubd zmm19, zmm4, zmm19
	vpmuldq zmm4, zmm13, ZMMWORD PTR [r9+1600]
	vmovshdup zmm29{{k1}}, zmm4
	vpmulld zmm13, zmm13, ZMMWORD PTR [r9+1536]
	vpmulld zmm29, zmm29, zmm15
	vpsubd zmm29, zmm13, zmm29
	vpmuldq zmm13, zmm21, ZMMWORD PTR [r9+1728]
	vpmulld zmm21, zmm21, ZMMWORD PTR [r9+1664]
	vmovshdup zmm3{{k1}}, zmm13
	vpmuldq zmm28, zmm2, ZMMWORD PTR [r9+1984]
	vpmulld zmm2, zmm2, ZMMWORD PTR [r9+1920]
	vpmulld zmm3, zmm3, zmm15
	vmovshdup zmm12{{k1}}, zmm28
	vpmuldq zmm4, zmm14, ZMMWORD PTR [r9+2112]
	vpmulld zmm14, zmm14, ZMMWORD PTR [r9+2048]
	vpmulld zmm12, zmm12, zmm15
	vmovshdup zmm1{{k1}}, zmm4
	vpmuldq zmm13, zmm27, ZMMWORD PTR [r9+2368]
	vpsubd zmm3, zmm21, zmm3
	vpmulld zmm1, zmm1, zmm15
	vpmulld zmm27, zmm27, ZMMWORD PTR [r9+2304]
	vpmuldq zmm21, zmm18, ZMMWORD PTR [r9+2496]
	vpmulld zmm18, zmm18, ZMMWORD PTR [r9+2432]
	vmovshdup zmm30{{k1}}, zmm13
	vpaddd zmm28, zmm17, zmm22
	vpsubd zmm22, zmm17, zmm22
	vpsubd zmm12, zmm2, zmm12
	vpmulld zmm30, zmm30, zmm15
	vmovshdup zmm23{{k1}}, zmm21
	vpaddd zmm2, zmm25, zmm20
	vpsubd zmm20, zmm25, zmm20
	vpmulld zmm23, zmm23, zmm15
	vpaddd zmm25, zmm24, zmm29
	vpsubd zmm29, zmm24, zmm29
	vpsubd zmm1, zmm14, zmm1
	vpaddd zmm14, zmm19, zmm3
	vpsubd zmm3, zmm19, zmm3
	vpaddd zmm19, zmm28, zmm12
	vpsubd zmm12, zmm28, zmm12
	vpaddd zmm28, zmm22, zmm1
	vpsubd zmm1, zmm22, zmm1
	vmovdqa64 zmm22, zmm0
	vpermt2d zmm22, zmm6, zmm16
	vmovdqa64 zmm24, zmm31
	vpermt2d zmm24, zmm6, zmm26
	vpermt2d zmm0, zmm5, zmm16
	vmovdqa64 zmm17, zmm25
	vpermt2d zmm17, zmm6, zmm29
	vpermt2d zmm31, zmm5, zmm26
	vmovdqa64 zmm4, zmm14
	vpermt2d zmm4, zmm6, zmm3
	vpsubd zmm30, zmm27, zmm30
	vmovdqa64 zmm27, zmm19
	vpermt2d zmm27, zmm6, zmm12
	vpermt2d zmm25, zmm5, zmm29
	vpaddd zmm13, zmm2, zmm30
	vpsubd zmm30, zmm2, zmm30
	vpsubd zmm23, zmm18, zmm23
	vmovdqa64 zmm18, zmm28
	vpermt2d zmm18, zmm6, zmm1
	vmovdqa64 zmm2, zmm13
	vpermt2d zmm2, zmm6, zmm30
	vpermt2d zmm14, zmm5, zmm3
	vpaddd zmm21, zmm20, zmm23
	vpsubd zmm23, zmm20, zmm23
	vmovshdup zmm20, zmm22
	vpermt2d zmm19, zmm5, zmm12
	vmovdqa64 zmm16, zmm21
	vpermt2d zmm16, zmm6, zmm23
	vpermt2d zmm28, zmm5, zmm1
	vmovshdup zmm26, zmm24
	vpermt2d zmm13, zmm5, zmm30
	vmovshdup zmm29, zmm17
	vpermt2d zmm21, zmm5, zmm23
	vmovshdup zmm3, zmm4
	vpmuldq zmm20, zmm20, ZMMWORD PTR [r9+2880]
	vpmuldq zmm26, zmm26, ZMMWORD PTR [r9+3008]
	vpmuldq zmm29, zmm29, ZMMWORD PTR [r9+3136]
	vpmuldq zmm3, zmm3, ZMMWORD PTR [r9+3264]
	vmovshdup zmm12, zmm27
	vmovshdup zmm1, zmm18
	vpmuldq zmm12, zmm12, ZMMWORD PTR [r9+3392]
	vpmuldq zmm1, zmm1, ZMMWORD PTR [r9+3520]
	vpmuldq zmm30, zmm22, ZMMWORD PTR [r9+2880]
	vmovshdup zmm20{{k1}}, zmm30
	vpmulld zmm22, zmm22, ZMMWORD PTR [r9+2816]
	vpmulld zmm20, zmm20, zmm15
	vpsubd zmm20, zmm22, zmm20
	vmovshdup zmm22, zmm2
	vpmuldq zmm22, zmm22, ZMMWORD PTR [r9+3648]
	vpaddd zmm23, zmm0, zmm20
	vpsubd zmm20, zmm0, zmm20
	vmovdqa64 zmm0, zmm23
	vpermt2d zmm0, zmm5, zmm20
	vpermt2d zmm23, zmm6, zmm20
	vmovshdup zmm30, zmm23
	vpmuldq zmm30, zmm30, ZMMWORD PTR [r9+4032]
	vpmuldq zmm20, zmm23, ZMMWORD PTR [r9+4032]
	vmovshdup zmm30{{k1}}, zmm20
	vpmulld zmm23, zmm23, ZMMWORD PTR [r9+3968]
	vpmulld zmm30, zmm30, zmm15
	vpsubd zmm30, zmm23, zmm30
	vpaddd zmm23, zmm0, zmm30
	vpsubd zmm30, zmm0, zmm30
	vmovdqa64 zmm0, zmm23
	vpermt2d zmm0, zmm5, zmm30
	vpermt2d zmm23, zmm6, zmm30
	vmovshdup zmm20, zmm23
	vpmuldq zmm20, zmm20, ZMMWORD PTR [r9+5184]
	vpmuldq zmm30, zmm23, ZMMWORD PTR [r9+5184]
	vmovshdup zmm20{{k1}}, zmm30
	vpmulld zmm23, zmm23, ZMMWORD PTR [r9+5120]
	vpmulld zmm20, zmm20, zmm15
	vpsubd zmm20, zmm23, zmm20
	vpaddd zmm23, zmm0, zmm20
	vpsubd zmm20, zmm0, zmm20
	vmovdqa64 zmm0, zmm23
	vpermt2d zmm0, zmm7, zmm20
	vpermt2d zmm23, zmm8, zmm20
	vmovshdup zmm30, zmm23
	vpmuldq zmm30, zmm30, ZMMWORD PTR [r9+6400]
	vpmuldq zmm20, zmm23, ZMMWORD PTR [r9+6336]
	vmovshdup zmm30{{k1}}, zmm20
	vpmulld zmm23, zmm23, ZMMWORD PTR [r9+6272]
	vpmulld zmm30, zmm30, zmm15
	vpsubd zmm30, zmm23, zmm30
	vpaddd zmm23, zmm0, zmm30
	vpsubd zmm30, zmm0, zmm30
	vmovdqa64 zmm0, zmm23
	vpermt2d zmm0, zmm10, zmm30
	vpermt2d zmm23, zmm11, zmm30
	vmovdqu32 ZMMWORD PTR [rdi+0], zmm0
	vmovshdup zmm20, zmm16
	vmovdqu32 ZMMWORD PTR [rdi+64], zmm23
	vpmuldq zmm30, zmm24, ZMMWORD PTR [r9+3008]
	vpmulld zmm24, zmm24, ZMMWORD PTR [r9+2944]
	vpmuldq zmm20, zmm20, ZMMWORD PTR [r9+3776]
	vmovshdup zmm26{{k1}}, zmm30
	vpmuldq zmm0, zmm17, ZMMWORD PTR [r9+3136]
	vpmulld zmm17, zmm17, ZMMWORD PTR [r9+3072]
	vpmulld zmm26, zmm26, zmm15
	vmovshdup zmm29{{k1}}, zmm0
	vpmuldq zmm23, zmm4, ZMMWORD PTR [r9+3264]
	vpmulld zmm4, zmm4, ZMMWORD PTR [r9+3200]
	vpmulld zmm29, zmm29, zmm15
	vmovshdup zmm3{{k1}}, zmm23
	vpmuldq zmm30, zmm27, ZMMWORD PTR [r9+3392]
	vpsubd zmm26, zmm24, zmm26
	vpmulld zmm3, zmm3, zmm15
	vpmulld zmm27, zmm27, ZMMWORD PTR [r9+3328]
	vpmuldq zmm24, zmm18, ZMMWORD PTR [r9+3520]
	vpmulld zmm18, zmm18, ZMMWORD PTR [r9+3456]
	vmovshdup zmm12{{k1}}, zmm30
	vpmuldq zmm0, zmm2, ZMMWORD PTR [r9+3648]
	vpsubd zmm29, zmm17, zmm29
	vpmulld zmm12, zmm12, zmm15
	vpmulld zmm2, zmm2, ZMMWORD PTR [r9+3584]
	vmovshdup zmm1{{k1}}, zmm24
	vpmuldq zmm17, zmm16, ZMMWORD PTR [r9+3776]
	vpmulld zmm16, zmm16, ZMMWORD PTR [r9+3712]
	vpmulld zmm1, zmm1, zmm15
	vmovshdup zmm22{{k1}}, zmm0
	vpsubd zmm3, zmm4, zmm3
	vpaddd zmm4, zmm31, zmm26
	vpsubd zmm26, zmm31, zmm26
	vpmulld zmm22, zmm22, zmm15
	vmovshdup zmm20{{k1}}, zmm17
	vpaddd zmm31, zmm25, zmm29
	vpsubd zmm29, zmm25, zmm29
	vpmulld zmm20, zmm20, zmm15
	vpaddd zmm25, zmm14, zmm3
	vpsubd zmm12, zmm27, zmm12
	vpsubd zmm3, zmm14, zmm3
	vmovdqa64 zmm14, zmm4
	vpermt2d zmm14, zmm6, zmm26
	vpaddd zmm27, zmm19, zmm12
	vpsubd zmm12, zmm19, zmm12
	vmovdqa64 zmm19, zmm31
	vpermt2d zmm19, zmm6, zmm29
	vmovdqa64 zmm23, zmm25
	vpermt2d zmm23, zmm6, zmm3
	vpermt2d zmm4, zmm5, zmm26
	vpsubd zmm1, zmm18, zmm1
	vmovdqa64 zmm18, zmm27
	vpermt2d zmm18, zmm6, zmm12
	vmovshdup zmm30, zmm14
	vpermt2d zmm31, zmm5, zmm29
	vpaddd zmm24, zmm28, zmm1
	vpsubd zmm1, zmm28, zmm1
	vpsubd zmm22, zmm2, zmm22
	vmovshdup zmm2, zmm19
	vmovdqa64 zmm28, zmm24
	vpermt2d zmm28, zmm6, zmm1
	vpermt2d zmm25, zmm5, zmm3
	vpaddd zmm0, zmm13, zmm22
	vpsubd zmm20, zmm16, zmm20
	vpsubd zmm22, zmm13, zmm22
	vmovshdup zmm13, zmm23
	vpaddd zmm16, zmm21, zmm20
	vpsubd zmm20, zmm21, zmm20
	vmovdqa64 zmm21, zmm0
	vpermt2d zmm21, zmm6, zmm22
	vpermt2d zmm27, zmm5, zmm12
	vmovdqa64 zmm17, zmm16
	vpermt2d zmm17, zmm6, zmm20
	vpermt2d zmm24, zmm5, zmm1
	vmovshdup zmm26, zmm18
	vpermt2d zmm0, zmm5, zmm22
	vmovshdup zmm29, zmm28
	vpermt2d zmm16, zmm5, zmm20
	vmovshdup zmm3, zmm21
	vpmuldq zmm30, zmm30, ZMMWORD PTR [r9+4160]
	vpmuldq zmm2, zmm2, ZMMWORD PTR [r9+4288]
	vpmuldq zmm13, zmm13, ZMMWORD PTR [r9+4416]
	vpmuldq zmm26, zmm26, ZMMWORD PTR [r9+4544]
	vpmuldq zmm29, zmm29, ZMMWORD PTR [r9+4672]
	vpmuldq zmm3, zmm3, ZMMWORD PTR [r9+4800]
	vmovshdup zmm12, zmm17
	vpmuldq zmm1, zmm14, ZMMWORD PTR [r9+4160]
	vpmulld zmm14, zmm14, ZMMWORD PTR [r9+4096]
	vpmuldq zmm12, zmm12, ZMMWORD PTR [r9+4928]
	vmovshdup zmm30{{k1}}, zmm1
	vpmuldq zmm22, zmm19, ZMMWORD PTR [r9+4288]
	vpmulld zmm19, zmm19, ZMMWORD PTR [r9+4224]
	vpmulld zmm30, zmm30, zmm15
	vmovshdup zmm2{{k1}}, zmm22
	vpmuldq zmm20, zmm23, ZMMWORD PTR [r9+4416]
	vpmulld zmm23, zmm23, ZMMWORD PTR [r9+4352]
	vpmulld zmm2, zmm2, zmm15
	vmovshdup zmm13{{k1}}, zmm20
	vpmuldq zmm1, zmm18, ZMMWORD PTR [r9+4544]
	vpsubd zmm30, zmm14, zmm30
	vpmulld zmm13, zmm13, zmm15
	vpmulld zmm18, zmm18, ZMMWORD PTR [r9+4480]
	vpmuldq zmm14, zmm28, ZMMWORD PTR [r9+4672]
	vpmulld zmm28, zmm28, ZMMWORD PTR [r9+4608]
	vmovshdup zmm26{{k1}}, zmm1
	vpmuldq zmm22, zmm21, ZMMWORD PTR [r9+4800]
	vpsubd zmm2, zmm19, zmm2
	vpmulld zmm26, zmm26, zmm15
	vpmulld zmm21, zmm21, ZMMWORD PTR [r9+4736]
	vmovshdup zmm29{{k1}}, zmm14
	vpmuldq zmm19, zmm17, ZMMWORD PTR [r9+4928]
	vpmulld zmm17, zmm17, ZMMWORD PTR [r9+4864]
	vpmulld zmm29, zmm29, zmm15
	vmovshdup zmm3{{k1}}, zmm22
	vpsubd zmm13, zmm23, zmm13
	vpaddd zmm23, zmm4, zmm30
	vpsubd zmm30, zmm4, zmm30
	vpmulld zmm3, zmm3, zmm15
	vmovshdup zmm12{{k1}}, zmm19
	vpaddd zmm4, zmm31, zmm2
	vpsubd zmm2, zmm31, zmm2
	vpmulld zmm12, zmm12, zmm15
	vpaddd zmm31, zmm25, zmm13
	vpsubd zmm26, zmm18, zmm26
	vpsubd zmm13, zmm25, zmm13
	vmovdqa64 zmm25, zmm23
	vpermt2d zmm25, zmm6, zmm30
	vpaddd zmm18, zmm27, zmm26
	vpsubd zmm26, zmm27, zmm26
	vmovdqa64 zmm27, zmm4
	vpermt2d zmm27, zmm6, zmm2
	vmovdqa64 zmm20, zmm31
	vpermt2d zmm20, zmm6, zmm13
	vpermt2d zmm23, zmm5, zmm30
	vpsubd zmm29, zmm28, zmm29
	vmovdqa64 zmm28, zmm18
	vpermt2d zmm28, zmm6, zmm26
	vmovshdup zmm1, zmm25
	vpermt2d zmm4, zmm5, zmm2
	vpaddd zmm14, zmm24, zmm29
	vpsubd zmm29, zmm24, zmm29
	vpsubd zmm3, zmm21, zmm3
	vmovshdup zmm21, zmm27
	vmovdqa64 zmm24, zmm14
	vpermt2d zmm24, zmm6, zmm29
	vpermt2d zmm31, zmm5, zmm13
	vpaddd zmm22, zmm0, zmm3
	vpsubd zmm12, zmm17, zmm12
	vpsubd zmm3, zmm0, zmm3
	vmovshdup zmm0, zmm20
	vpaddd zmm17, zmm16, zmm12
	vpsubd zmm12, zmm16, zmm12
	vmovdqa64 zmm16, zmm22
	vpermt2d zmm16, zmm6, zmm3
	vpermt2d zmm18, zmm5, zmm26
	vmovdqa64 zmm19, zmm17
	vpermt2d zmm19, zmm6, zmm12
	vpermt2d zmm14, zmm5, zmm29
	vmovshdup zmm30, zmm28
	vpermt2d zmm22, zmm5, zmm3
	vmovshdup zmm2, zmm24
	vpermt2d zmm17, zmm5, zmm12
	vmovshdup zmm13, zmm16
	vpmuldq zmm1, zmm1, ZMMWORD PTR [r9+5312]
	vpmuldq zmm21, zmm21, ZMMWORD PTR [r9+5440]
	vpmuldq zmm0, zmm0, ZMMWORD PTR [r9+5568]
	vpmuldq zmm30, zmm30, ZMMWORD PTR [r9+5696]
	vpmuldq zmm2, zmm2, ZMMWORD PTR [r9+5824]
	vpmuldq zmm13, zmm13, ZMMWORD PTR [r9+5952]
	vmovshdup zmm26, zmm19
	vpmuldq zmm29, zmm25, ZMMWORD PTR [r9+5312]
	vpmulld zmm25, zmm25, ZMMWORD PTR [r9+5248]
	vpmuldq zmm26, zmm26, ZMMWORD PTR [r9+6080]
	vmovshdup zmm1{{k1}}, zmm29
	vpmuldq zmm3, zmm27, ZMMWORD PTR [r9+5440]
	vpmulld zmm27, zmm27, ZMMWORD PTR [r9+5376]
	vpmulld zmm1, zmm1, zmm15
	vmovshdup zmm21{{k1}}, zmm3
	vpmuldq zmm12, zmm20, ZMMWORD PTR [r9+5568]
	vpmulld zmm20, zmm20, ZMMWORD PTR [r9+5504]
	vpmulld zmm21, zmm21, zmm15
	vmovshdup zmm0{{k1}}, zmm12
	vpmuldq zmm29, zmm28, ZMMWORD PTR [r9+5696]
	vpsubd zmm1, zmm25, zmm1
	vpmulld zmm0, zmm0, zmm15
	vpmulld zmm28, zmm28, ZMMWORD PTR [r9+5632]
	vpmuldq zmm25, zmm24, ZMMWORD PTR [r9+5824]
	vpmulld zmm24, zmm24, ZMMWORD PTR [r9+5760]
	vmovshdup zmm30{{k1}}, zmm29
	vpmuldq zmm3, zmm16, ZMMWORD PTR [r9+5952]
	vpsubd zmm21, zmm27, zmm21
	vpmulld zmm30, zmm30, zmm15
	vpmulld zmm16, zmm16, ZMMWORD PTR [r9+5888]
	vmovshdup zmm2{{k1}}, zmm25
	vpmuldq zmm27, zmm19, ZMMWORD PTR [r9+6080]
	vpmulld zmm19, zmm19, ZMMWORD PTR [r9+6016]
	vpmulld zmm2, zmm2, zmm15
	vmovshdup zmm13{{k1}}, zmm3
	vpsubd zmm0, zmm20, zmm0
	vpaddd zmm20, zmm23, zmm1
	vpsubd zmm1, zmm23, zmm1
	vpmulld zmm13, zmm13, zmm15
	vmovshdup zmm26{{k1}}, zmm27
	vpaddd zmm23, zmm4, zmm21
	vpsubd zmm21, zmm4, zmm21
	vpmulld zmm26, zmm26, zmm15
	vpaddd zmm4, zmm31, zmm0
	vpsubd zmm30, zmm28, zmm30
	vpsubd zmm0, zmm31, zmm0
	vmovdqa64 zmm31, zmm20
	vpermt2d zmm31, zmm8, zmm1
	vpaddd zmm28, zmm18, zmm30
	vpsubd zmm30, zmm18, zmm30
	vmovdqa64 zmm18, zmm23
	vpermt2d zmm18, zmm8, zmm21
	vmovdqa64 zmm12, zmm4
	vpermt2d zmm12, zmm8, zmm0
	vpermt2d zmm20, zmm7, zmm1
	vpsubd zmm2, zmm24, zmm2
	vmovdqa64 zmm24, zmm28
	vpermt2d zmm24, zmm8, zmm30
	vmovshdup zmm29, zmm31
	vpermt2d zmm23, zmm7, zmm21
	vpaddd zmm25, zmm14, zmm2
	vpsubd zmm2, zmm14, zmm2
	vpsubd zmm13, zmm16, zmm13
	vmovshdup zmm16, zmm18
	vmovdqa64 zmm14, zmm25
	vpermt2d zmm14, zmm8, zmm2
	vpermt2d zmm4, zmm7, zmm0
	vpaddd zmm3, zmm22, zmm13
	vpsubd zmm26, zmm19, zmm26
	vpsubd zmm13, zmm22, zmm13
	vmovshdup zmm22, zmm12
	vpaddd zmm19, zmm17, zmm26
	vpsubd zmm26, zmm17, zmm26
	vmovdqa64 zmm17, zmm3
	vpermt2d zmm17, zmm8, zmm13
	vpermt2d zmm28, zmm7, zmm30
	vmovdqa64 zmm27, zmm19
	vpermt2d zmm27, zmm8, zmm26
	vpermt2d zmm25, zmm7, zmm2
	vmovshdup zmm1, zmm24
	vpermt2d zmm3, zmm7, zmm13
	vmovshdup zmm21, zmm14
	vpermt2d zmm19, zmm7, zmm26
	vmovshdup zmm0, zmm17
	vpmuldq zmm29, zmm29, ZMMWORD PTR [r9+6592]
	vpmuldq zmm16, zmm16, ZMMWORD PTR [r9+6784]
	vpmuldq zmm22, zmm22, ZMMWORD PTR [r9+6976]
	vpmuldq zmm1, zmm1, ZMMWORD PTR [r9+7168]
	vpmuldq zmm21, zmm21, ZMMWORD PTR [r9+7360]
	vpmuldq zmm0, zmm0, ZMMWORD PTR [r9+7552]
	vmovshdup zmm30, zmm27
	vpmuldq zmm2, zmm31, ZMMWORD PTR [r9+6528]
	vpmulld zmm31, zmm31, ZMMWORD PTR [r9+6464]
	vpmuldq zmm30, zmm30, ZMMWORD PTR [r9+7744]
	vmovshdup zmm29{{k1}}, zmm2
	vpmuldq zmm13, zmm18, ZMMWORD PTR [r9+6720]
	vpmulld zmm18, zmm18, ZMMWORD PTR [r9+6656]
	vpmulld zmm29, zmm29, zmm15
	vmovshdup zmm16{{k1}}, zmm13
	vpmuldq zmm26, zmm12, ZMMWORD PTR [r9+6912]
	vpmulld zmm12, zmm12, ZMMWORD PTR [r9+6848]
	vpmulld zmm16, zmm16, zmm15
	vmovshdup zmm22{{k1}}, zmm26
	vpmuldq zmm2, zmm24, ZMMWORD PTR [r9+7104]
	vpsubd zmm29, zmm31, zmm29
	vpmulld zmm22, zmm22, zmm15
	vpmulld zmm24, zmm24, ZMMWORD PTR [r9+7040]
	vpmuldq zmm31, zmm14, ZMMWORD PTR [r9+7296]
	vpmulld zmm14, zmm14, ZMMWORD PTR [r9+7232]
	vmovshdup zmm1{{k1}}, zmm2
	vpmuldq zmm13, zmm17, ZMMWORD PTR [r9+7488]
	vpsubd zmm16, zmm18, zmm16
	vpmulld zmm1, zmm1, zmm15
	vpmulld zmm17, zmm17, ZMMWORD PTR [r9+7424]
	vmovshdup zmm21{{k1}}, zmm31
	vpmuldq zmm18, zmm27, ZMMWORD PTR [r9+7680]
	vpmulld zmm27, zmm27, ZMMWORD PTR [r9+7616]
	vpmulld zmm21, zmm21, zmm15
	vmovshdup zmm0{{k1}}, zmm13
	vpsubd zmm22, zmm12, zmm22
	vpaddd zmm12, zmm20, zmm29
	vpsubd zmm29, zmm20, zmm29
	vpmulld zmm0, zmm0, zmm15
	vmovshdup zmm30{{k1}}, zmm18
	vpaddd zmm20, zmm23, zmm16
	vpsubd zmm16, zmm23, zmm16
	vpmulld zmm30, zmm30, zmm15
	vpaddd zmm23, zmm4, zmm22
	vpsubd zmm1, zmm24, zmm1
	vpsubd zmm22, zmm4, zmm22
	vmovdqa64 zmm4, zmm12
	vpermt2d zmm4, zmm10, zmm29
	vpaddd zmm24, zmm28, zmm1
	vpsubd zmm1, zmm28, zmm1
	vpermt2d zmm12, zmm11, zmm29
	vmovdqa64 zmm28, zmm20
	vpermt2d zmm28, zmm10, zmm16
	vpermt2d zmm20, zmm11, zmm16
	vpsubd zmm21, zmm14, zmm21
	vmovdqa64 zmm14, zmm23
	vpermt2d zmm14, zmm10, zmm22
	vpermt2d zmm23, zmm11, zmm22
	vpaddd zmm26, zmm25, zmm21
	vpsubd zmm21, zmm25, zmm21
	vmovdqa64 zmm25, zmm24
	vpermt2d zmm25, zmm10, zmm1
	vpsubd zmm0, zmm17, zmm0
	vpermt2d zmm24, zmm11, zmm1
	vmovdqa64 zmm17, zmm26
	vpermt2d zmm17, zmm10, zmm21
	vpaddd zmm2, zmm3, zmm0
	vpsubd zmm0, zmm3, zmm0
	vpsubd zmm30, zmm27, zmm30
	vpermt2d zmm26, zmm11, zmm21
	vmovdqa64 zmm27, zmm2
	vpermt2d zmm27, zmm10, zmm0
	vpaddd zmm3, zmm19, zmm30
	vpsubd zmm30, zmm19, zmm30
	vpermt2d zmm2, zmm11, zmm0
	vmovdqu32 ZMMWORD PTR [rdi+128], zmm4
	vmovdqu32 ZMMWORD PTR [rdi+192], zmm12
	vmovdqu32 ZMMWORD PTR [rdi+256], zmm28
	vmovdqu32 ZMMWORD PTR [rdi+320], zmm20
	vmovdqu32 ZMMWORD PTR [rdi+384], zmm14
	vmovdqu32 ZMMWORD PTR [rdi+448], zmm23
	vmovdqu32 ZMMWORD PTR [rdi+512], zmm25
	vmovdqu32 ZMMWORD PTR [rdi+576], zmm24
	vmovdqu32 ZMMWORD PTR [rdi+640], zmm17
	vmovdqa64 zmm19, zmm3
	vpermt2d zmm19, zmm10, zmm30
	vpermt2d zmm3, zmm11, zmm30
	vmovdqu32 ZMMWORD PTR [rdi+704], zmm26
	vmovdqu32 ZMMWORD PTR [rdi+768], zmm27
	vmovdqu32 ZMMWORD PTR [rdi+832], zmm2
	vmovdqu32 ZMMWORD PTR [rdi+896], zmm19
	vmovdqu32 ZMMWORD PTR [rdi+960], zmm3
	vzeroupper
	ret"#) }
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_mldsa_ntt16_avx512() { core::arch::naked_asm!(r#"	lea r9, [rip + {VG_MLDSA_ZETAS_AVX512}]
	vmovdqu32 zmm15, ZMMWORD PTR [r9]
	vmovdqu32 zmm0, ZMMWORD PTR [rdi+0]
	vmovdqu32 zmm1, ZMMWORD PTR [rdi+64]
	vmovdqu32 zmm2, ZMMWORD PTR [rdi+128]
	vmovdqu32 zmm3, ZMMWORD PTR [rdi+192]
	vmovdqu32 zmm4, ZMMWORD PTR [rdi+256]
	vmovdqu32 zmm12, ZMMWORD PTR [rdi+320]
	vmovdqu32 zmm13, ZMMWORD PTR [rdi+384]
	vmovdqu32 zmm14, ZMMWORD PTR [rdi+448]
	vmovdqu32 zmm19, ZMMWORD PTR [rdi+512]
	vmovdqu32 zmm20, ZMMWORD PTR [rdi+576]
	vmovdqu32 zmm21, ZMMWORD PTR [rdi+640]
	vmovdqu32 zmm22, ZMMWORD PTR [rdi+704]
	vmovdqu32 zmm23, ZMMWORD PTR [rdi+768]
	vmovdqu32 zmm24, ZMMWORD PTR [rdi+832]
	vmovdqu32 zmm25, ZMMWORD PTR [rdi+896]
	vmovdqu32 zmm26, ZMMWORD PTR [rdi+960]
	jmp {core}"#, VG_MLDSA_ZETAS_AVX512 = sym crate::consts::VG_MLDSA_ZETAS_AVX512, core = sym vg_mldsa_ntt_core) }
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_mldsa_mask_ntt_avx512() { core::arch::naked_asm!("cmp ecx, 640\njne {a}\njmp {b}", a = sym m576, b = sym m640) }
