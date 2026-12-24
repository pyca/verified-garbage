// The functions of `src/internal/vg_p384_group_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_group_ifma:
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
20:
	add r11, 32
	sub rcx, 1
	jne 20b
	vpbroadcastq ymm0, QWORD PTR [rdi+4096]
	vpbroadcastq ymm1, QWORD PTR [rdi+4128]
	vpbroadcastq ymm2, QWORD PTR [rdi+4160]
	vpbroadcastq ymm3, QWORD PTR [rdi+4192]
	vpbroadcastq ymm4, QWORD PTR [rdi+4224]
	vpbroadcastq ymm5, QWORD PTR [rdi+4256]
	vpbroadcastq ymm6, QWORD PTR [rdi+4288]
	vpbroadcastq ymm7, QWORD PTR [rdi+4320]
	movzx eax, BYTE PTR [rdi+3296]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+4352]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4384]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4416]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4448]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4480]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4512]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4544]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4576]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3297]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+4608]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4640]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4672]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4704]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4736]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4768]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4800]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4832]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3298]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+4864]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4896]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4928]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4960]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4992]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5024]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5056]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5088]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3299]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+5120]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5152]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5184]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5216]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5248]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5280]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5312]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5344]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3300]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+5376]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5408]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5440]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5472]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5504]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5536]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5568]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5600]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3301]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+5632]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5664]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5696]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5728]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5760]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5792]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5824]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5856]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3302]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+5888]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5920]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5952]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5984]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6016]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6048]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6080]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6112]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	vmovdqu64 YMMWORD PTR [rdi+1664], ymm0
	vmovdqu64 YMMWORD PTR [rdi+1696], ymm1
	vmovdqu64 YMMWORD PTR [rdi+1728], ymm2
	vmovdqu64 YMMWORD PTR [rdi+1760], ymm3
	vmovdqu64 YMMWORD PTR [rdi+1792], ymm4
	vmovdqu64 YMMWORD PTR [rdi+1824], ymm5
	vmovdqu64 YMMWORD PTR [rdi+1856], ymm6
	vmovdqu64 YMMWORD PTR [rdi+1888], ymm7
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
21:
	vmovdqu64 ymm16, YMMWORD PTR [r11+1664]
	vmovdqu64 YMMWORD PTR [r11+1152], ymm16
	add r11, 32
	sub rcx, 1
	jne 21b
	vpbroadcastq ymm0, QWORD PTR [rdi+4104]
	vpbroadcastq ymm1, QWORD PTR [rdi+4136]
	vpbroadcastq ymm2, QWORD PTR [rdi+4168]
	vpbroadcastq ymm3, QWORD PTR [rdi+4200]
	vpbroadcastq ymm4, QWORD PTR [rdi+4232]
	vpbroadcastq ymm5, QWORD PTR [rdi+4264]
	vpbroadcastq ymm6, QWORD PTR [rdi+4296]
	vpbroadcastq ymm7, QWORD PTR [rdi+4328]
	movzx eax, BYTE PTR [rdi+3304]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+4360]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4392]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4424]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4456]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4488]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4520]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4552]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4584]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3305]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+4616]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4648]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4680]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4712]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4744]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4776]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4808]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4840]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3306]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+4872]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4904]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4936]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4968]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5000]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5032]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5064]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5096]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3307]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+5128]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5160]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5192]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5224]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5256]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5288]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5320]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5352]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3308]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+5384]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5416]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5448]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5480]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5512]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5544]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5576]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5608]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3309]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+5640]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5672]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5704]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5736]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5768]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5800]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5832]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5864]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3310]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+5896]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5928]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5960]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5992]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6024]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6056]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6088]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6120]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	vmovdqu64 YMMWORD PTR [rdi+1920], ymm0
	vmovdqu64 YMMWORD PTR [rdi+1952], ymm1
	vmovdqu64 YMMWORD PTR [rdi+1984], ymm2
	vmovdqu64 YMMWORD PTR [rdi+2016], ymm3
	vmovdqu64 YMMWORD PTR [rdi+2048], ymm4
	vmovdqu64 YMMWORD PTR [rdi+2080], ymm5
	vmovdqu64 YMMWORD PTR [rdi+2112], ymm6
	vmovdqu64 YMMWORD PTR [rdi+2144], ymm7
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
22:
	vmovdqu64 ymm16, YMMWORD PTR [r11+1920]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1152]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3520]
	vpaddq ymm19, ymm16, ymm18
	vpsubq ymm19, ymm19, ymm17
	vpaddq ymm20, ymm17, ymm16
	vmovdqu64 YMMWORD PTR [r11+1152], ymm19
	vmovdqu64 YMMWORD PTR [r11+1664], ymm20
	add r11, 32
	sub rcx, 1
	jne 22b
	vpbroadcastq ymm0, QWORD PTR [rdi+4112]
	vpbroadcastq ymm1, QWORD PTR [rdi+4144]
	vpbroadcastq ymm2, QWORD PTR [rdi+4176]
	vpbroadcastq ymm3, QWORD PTR [rdi+4208]
	vpbroadcastq ymm4, QWORD PTR [rdi+4240]
	vpbroadcastq ymm5, QWORD PTR [rdi+4272]
	vpbroadcastq ymm6, QWORD PTR [rdi+4304]
	vpbroadcastq ymm7, QWORD PTR [rdi+4336]
	movzx eax, BYTE PTR [rdi+3312]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+4368]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4400]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4432]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4464]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4496]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4528]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4560]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4592]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3313]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+4624]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4656]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4688]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4720]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4752]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4784]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4816]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4848]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3314]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+4880]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4912]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4944]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4976]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5008]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5040]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5072]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5104]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3315]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+5136]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5168]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5200]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5232]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5264]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5296]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5328]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5360]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3316]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+5392]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5424]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5456]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5488]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5520]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5552]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5584]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5616]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3317]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+5648]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5680]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5712]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5744]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5776]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5808]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5840]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5872]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3318]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+5904]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5936]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5968]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6000]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6032]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6064]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6096]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6128]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
23:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2240]
	vmovdqu64 YMMWORD PTR [r11+1920], ymm16
	add r11, 32
	sub rcx, 1
	jne 23b
	vpbroadcastq ymm0, QWORD PTR [rdi+4120]
	vpbroadcastq ymm1, QWORD PTR [rdi+4152]
	vpbroadcastq ymm2, QWORD PTR [rdi+4184]
	vpbroadcastq ymm3, QWORD PTR [rdi+4216]
	vpbroadcastq ymm4, QWORD PTR [rdi+4248]
	vpbroadcastq ymm5, QWORD PTR [rdi+4280]
	vpbroadcastq ymm6, QWORD PTR [rdi+4312]
	vpbroadcastq ymm7, QWORD PTR [rdi+4344]
	movzx eax, BYTE PTR [rdi+3320]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+4376]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4408]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4440]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4472]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4504]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4536]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4568]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4600]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3321]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+4632]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4664]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4696]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4728]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4760]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4792]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4824]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4856]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3322]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+4888]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4920]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4952]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+4984]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5016]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5048]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5080]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5112]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3323]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+5144]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5176]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5208]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5240]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5272]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5304]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5336]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5368]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3324]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+5400]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5432]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5464]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5496]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5528]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5560]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5592]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5624]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3325]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+5656]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5688]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5720]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5752]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5784]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5816]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5848]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5880]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3326]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+5912]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5944]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+5976]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6008]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6040]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6072]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6104]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6136]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm1
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm2
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm3
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm4
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm5
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm6
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm7
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
24:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2496]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1920]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3520]
	vpaddq ymm19, ymm16, ymm18
	vpsubq ymm19, ymm19, ymm17
	vpaddq ymm20, ymm17, ymm16
	vmovdqu64 YMMWORD PTR [r11+1920], ymm19
	vmovdqu64 YMMWORD PTR [r11+2240], ymm20
	add r11, 32
	sub rcx, 1
	jne 24b
	lea r8, QWORD PTR [rdi+1152]
	lea r9, QWORD PTR [rdi+1920]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
25:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2752]
	vmovdqu64 YMMWORD PTR [r11+2496], ymm16
	add r11, 32
	sub rcx, 1
	jne 25b
	lea r8, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+3008]
	call {vg_p384_sqrmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
26:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3008]
	vmovdqu64 YMMWORD PTR [r11+2752], ymm16
	add r11, 32
	sub rcx, 1
	jne 26b
	lea r8, QWORD PTR [rdi+3008]
	lea r9, QWORD PTR [rdi+2496]
	lea rdx, QWORD PTR [rdi+3008]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
27:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1664]
	vmovdqu64 YMMWORD PTR [r11+384], ymm17
	vmovdqu64 YMMWORD PTR [r11+1664], ymm16
	add r11, 32
	sub rcx, 1
	jne 27b
	lea r8, QWORD PTR [rdi+384]
	lea r9, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+384]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
28:
	vmovdqu64 ymm16, YMMWORD PTR [r11+384]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2240]
	vmovdqu64 YMMWORD PTR [r11+3008], ymm17
	vmovdqu64 YMMWORD PTR [r11+2240], ymm16
	add r11, 32
	sub rcx, 1
	jne 28b
	lea r8, QWORD PTR [rdi+3008]
	lea r9, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+3008]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
29:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3008]
	vmovdqu64 YMMWORD PTR [r11+2752], ymm16
	add r11, 32
	sub rcx, 1
	jne 29b
	vpbroadcastq ymm0, QWORD PTR [rdi+6144]
	vpbroadcastq ymm1, QWORD PTR [rdi+6176]
	vpbroadcastq ymm2, QWORD PTR [rdi+6208]
	vpbroadcastq ymm3, QWORD PTR [rdi+6240]
	vpbroadcastq ymm4, QWORD PTR [rdi+6272]
	vpbroadcastq ymm5, QWORD PTR [rdi+6304]
	vpbroadcastq ymm6, QWORD PTR [rdi+6336]
	vpbroadcastq ymm7, QWORD PTR [rdi+6368]
	movzx eax, BYTE PTR [rdi+3296]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+6400]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6432]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6464]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6496]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6528]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6560]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6592]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6624]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3297]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+6656]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6688]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6720]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6752]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6784]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6816]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6848]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6880]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3298]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+6912]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6944]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6976]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7008]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7040]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7072]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7104]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7136]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3299]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+7168]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7200]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7232]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7264]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7296]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7328]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7360]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7392]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3300]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+7424]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7456]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7488]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7520]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7552]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7584]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7616]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7648]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3301]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+7680]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7712]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7744]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7776]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7808]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7840]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7872]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7904]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3302]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+7936]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7968]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+8000]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+8032]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+8064]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+8096]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+8128]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+8160]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3520]
	vpsubq ymm9, ymm9, ymm0
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3552]
	vpsubq ymm10, ymm10, ymm1
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3584]
	vpsubq ymm11, ymm11, ymm2
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3616]
	vpsubq ymm12, ymm12, ymm3
	vmovdqu64 ymm13, YMMWORD PTR [rdi+3648]
	vpsubq ymm13, ymm13, ymm4
	vmovdqu64 ymm14, YMMWORD PTR [rdi+3680]
	vpsubq ymm14, ymm14, ymm5
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3712]
	vpsubq ymm15, ymm15, ymm6
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3744]
	vpsubq ymm16, ymm16, ymm7
	movzx eax, BYTE PTR [rdi+3303]
	kmovw k1, eax
	vpblendmq zmm0 {k1}, zmm9, zmm0
	vpblendmq zmm1 {k1}, zmm10, zmm1
	vpblendmq zmm2 {k1}, zmm11, zmm2
	vpblendmq zmm3 {k1}, zmm12, zmm3
	vpblendmq zmm4 {k1}, zmm13, zmm4
	vpblendmq zmm5 {k1}, zmm14, zmm5
	vpblendmq zmm6 {k1}, zmm15, zmm6
	vpblendmq zmm7 {k1}, zmm16, zmm7
	vmovdqu64 YMMWORD PTR [rdi+384], ymm0
	vmovdqu64 YMMWORD PTR [rdi+416], ymm1
	vmovdqu64 YMMWORD PTR [rdi+448], ymm2
	vmovdqu64 YMMWORD PTR [rdi+480], ymm3
	vmovdqu64 YMMWORD PTR [rdi+512], ymm4
	vmovdqu64 YMMWORD PTR [rdi+544], ymm5
	vmovdqu64 YMMWORD PTR [rdi+576], ymm6
	vmovdqu64 YMMWORD PTR [rdi+608], ymm7
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
210:
	vmovdqu64 ymm16, YMMWORD PTR [r11+384]
	vmovdqu64 YMMWORD PTR [r11+3008], ymm16
	add r11, 32
	sub rcx, 1
	jne 210b
	vpbroadcastq ymm0, QWORD PTR [rdi+6152]
	vpbroadcastq ymm1, QWORD PTR [rdi+6184]
	vpbroadcastq ymm2, QWORD PTR [rdi+6216]
	vpbroadcastq ymm3, QWORD PTR [rdi+6248]
	vpbroadcastq ymm4, QWORD PTR [rdi+6280]
	vpbroadcastq ymm5, QWORD PTR [rdi+6312]
	vpbroadcastq ymm6, QWORD PTR [rdi+6344]
	vpbroadcastq ymm7, QWORD PTR [rdi+6376]
	movzx eax, BYTE PTR [rdi+3304]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+6408]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6440]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6472]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6504]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6536]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6568]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6600]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6632]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3305]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+6664]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6696]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6728]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6760]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6792]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6824]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6856]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6888]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3306]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+6920]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6952]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6984]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7016]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7048]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7080]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7112]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7144]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3307]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+7176]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7208]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7240]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7272]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7304]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7336]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7368]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7400]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3308]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+7432]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7464]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7496]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7528]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7560]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7592]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7624]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7656]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3309]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+7688]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7720]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7752]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7784]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7816]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7848]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7880]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7912]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3310]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+7944]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7976]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+8008]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+8040]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+8072]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+8104]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+8136]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+8168]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3520]
	vpsubq ymm9, ymm9, ymm0
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3552]
	vpsubq ymm10, ymm10, ymm1
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3584]
	vpsubq ymm11, ymm11, ymm2
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3616]
	vpsubq ymm12, ymm12, ymm3
	vmovdqu64 ymm13, YMMWORD PTR [rdi+3648]
	vpsubq ymm13, ymm13, ymm4
	vmovdqu64 ymm14, YMMWORD PTR [rdi+3680]
	vpsubq ymm14, ymm14, ymm5
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3712]
	vpsubq ymm15, ymm15, ymm6
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3744]
	vpsubq ymm16, ymm16, ymm7
	movzx eax, BYTE PTR [rdi+3311]
	kmovw k1, eax
	vpblendmq zmm0 {k1}, zmm9, zmm0
	vpblendmq zmm1 {k1}, zmm10, zmm1
	vpblendmq zmm2 {k1}, zmm11, zmm2
	vpblendmq zmm3 {k1}, zmm12, zmm3
	vpblendmq zmm4 {k1}, zmm13, zmm4
	vpblendmq zmm5 {k1}, zmm14, zmm5
	vpblendmq zmm6 {k1}, zmm15, zmm6
	vpblendmq zmm7 {k1}, zmm16, zmm7
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3008]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1920]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3520]
	vmovdqa64 ymm8, ymm17
	vpaddq ymm20, ymm16, ymm0
	vmovdqa64 ymm21, ymm0
	vpsllq ymm30, ymm18, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [rdi+1920], ymm20
	vmovdqa64 ymm0, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3040]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1952]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3552]
	vmovdqa64 ymm9, ymm17
	vpaddq ymm20, ymm16, ymm1
	vmovdqa64 ymm21, ymm1
	vpsllq ymm30, ymm18, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [rdi+1952], ymm20
	vmovdqa64 ymm1, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3072]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1984]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3584]
	vmovdqa64 ymm10, ymm17
	vpaddq ymm20, ymm16, ymm2
	vmovdqa64 ymm21, ymm2
	vpsllq ymm30, ymm18, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [rdi+1984], ymm20
	vmovdqa64 ymm2, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3104]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2016]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3616]
	vmovdqa64 ymm11, ymm17
	vpaddq ymm20, ymm16, ymm3
	vmovdqa64 ymm21, ymm3
	vpsllq ymm30, ymm18, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [rdi+2016], ymm20
	vmovdqa64 ymm3, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3136]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2048]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3648]
	vmovdqa64 ymm12, ymm17
	vpaddq ymm20, ymm16, ymm4
	vmovdqa64 ymm21, ymm4
	vpsllq ymm30, ymm18, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [rdi+2048], ymm20
	vmovdqa64 ymm4, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3168]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2080]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3680]
	vmovdqa64 ymm13, ymm17
	vpaddq ymm20, ymm16, ymm5
	vmovdqa64 ymm21, ymm5
	vpsllq ymm30, ymm18, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [rdi+2080], ymm20
	vmovdqa64 ymm5, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3200]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2112]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3712]
	vmovdqa64 ymm14, ymm17
	vpaddq ymm20, ymm16, ymm6
	vmovdqa64 ymm21, ymm6
	vpsllq ymm30, ymm18, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [rdi+2112], ymm20
	vmovdqa64 ymm6, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3232]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2144]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3744]
	vmovdqa64 ymm15, ymm17
	vpaddq ymm20, ymm16, ymm7
	vmovdqa64 ymm21, ymm7
	vpsllq ymm30, ymm18, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [rdi+2144], ymm20
	vmovdqa64 ymm7, ymm21
	lea rdx, QWORD PTR [rdi+384]
	call {vg_p384_mulrm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
211:
	vmovdqu64 ymm16, YMMWORD PTR [r11+384]
	vmovdqu64 YMMWORD PTR [r11+3008], ymm16
	add r11, 32
	sub rcx, 1
	jne 211b
	lea r8, QWORD PTR [rdi+384]
	call {vg_p384_sqrmr_ifma}
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3008]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2240]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3520]
	vpxorq ymm8, ymm8, ymm8
	vpsllq ymm30, ymm0, 1
	vpaddq ymm8, ymm8, ymm30
	vmovdqa64 ymm30, ymm18
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm8, ymm8, ymm30
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm8, ymm8, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
	vmovdqa64 ymm0, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3040]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2272]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3552]
	vpxorq ymm9, ymm9, ymm9
	vpsllq ymm30, ymm1, 1
	vpaddq ymm9, ymm9, ymm30
	vmovdqa64 ymm30, ymm18
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm9, ymm9, ymm30
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm9, ymm9, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
	vmovdqa64 ymm1, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3072]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2304]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3584]
	vpxorq ymm10, ymm10, ymm10
	vpsllq ymm30, ymm2, 1
	vpaddq ymm10, ymm10, ymm30
	vmovdqa64 ymm30, ymm18
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm10, ymm10, ymm30
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm10, ymm10, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
	vmovdqa64 ymm2, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3104]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2336]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3616]
	vpxorq ymm11, ymm11, ymm11
	vpsllq ymm30, ymm3, 1
	vpaddq ymm11, ymm11, ymm30
	vmovdqa64 ymm30, ymm18
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm11, ymm11, ymm30
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm11, ymm11, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
	vmovdqa64 ymm3, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3136]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2368]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3648]
	vpxorq ymm12, ymm12, ymm12
	vpsllq ymm30, ymm4, 1
	vpaddq ymm12, ymm12, ymm30
	vmovdqa64 ymm30, ymm18
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm12, ymm12, ymm30
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm12, ymm12, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
	vmovdqa64 ymm4, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3168]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2400]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3680]
	vpxorq ymm13, ymm13, ymm13
	vpsllq ymm30, ymm5, 1
	vpaddq ymm13, ymm13, ymm30
	vmovdqa64 ymm30, ymm18
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm13, ymm13, ymm30
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm13, ymm13, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
	vmovdqa64 ymm5, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3200]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2432]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3712]
	vpxorq ymm14, ymm14, ymm14
	vpsllq ymm30, ymm6, 1
	vpaddq ymm14, ymm14, ymm30
	vmovdqa64 ymm30, ymm18
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm14, ymm14, ymm30
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm14, ymm14, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
	vmovdqa64 ymm6, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3232]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2464]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3744]
	vpxorq ymm15, ymm15, ymm15
	vpsllq ymm30, ymm7, 1
	vpaddq ymm15, ymm15, ymm30
	vmovdqa64 ymm30, ymm18
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm15, ymm15, ymm30
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm15, ymm15, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
	vmovdqa64 ymm7, ymm16
	call {vg_p384_mulni_ifma}
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3008]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1920]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2240]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+1664]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3520]
	vmovdqa64 ymm8, ymm19
	vmovdqu64 YMMWORD PTR [rdi+1920], ymm0
	vpaddq ymm23, ymm16, ymm20
	vpsubq ymm23, ymm23, ymm18
	vmovdqa64 ymm0, ymm17
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm23
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3040]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1952]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2272]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+1696]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3552]
	vmovdqa64 ymm9, ymm19
	vmovdqu64 YMMWORD PTR [rdi+1952], ymm1
	vpaddq ymm23, ymm16, ymm20
	vpsubq ymm23, ymm23, ymm18
	vmovdqa64 ymm1, ymm17
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm23
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3072]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1984]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2304]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+1728]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3584]
	vmovdqa64 ymm10, ymm19
	vmovdqu64 YMMWORD PTR [rdi+1984], ymm2
	vpaddq ymm23, ymm16, ymm20
	vpsubq ymm23, ymm23, ymm18
	vmovdqa64 ymm2, ymm17
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm23
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3104]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2016]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2336]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+1760]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3616]
	vmovdqa64 ymm11, ymm19
	vmovdqu64 YMMWORD PTR [rdi+2016], ymm3
	vpaddq ymm23, ymm16, ymm20
	vpsubq ymm23, ymm23, ymm18
	vmovdqa64 ymm3, ymm17
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm23
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3136]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2048]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2368]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+1792]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3648]
	vmovdqa64 ymm12, ymm19
	vmovdqu64 YMMWORD PTR [rdi+2048], ymm4
	vpaddq ymm23, ymm16, ymm20
	vpsubq ymm23, ymm23, ymm18
	vmovdqa64 ymm4, ymm17
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm23
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3168]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2080]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2400]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+1824]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3680]
	vmovdqa64 ymm13, ymm19
	vmovdqu64 YMMWORD PTR [rdi+2080], ymm5
	vpaddq ymm23, ymm16, ymm20
	vpsubq ymm23, ymm23, ymm18
	vmovdqa64 ymm5, ymm17
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm23
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3200]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2112]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2432]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+1856]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3712]
	vmovdqa64 ymm14, ymm19
	vmovdqu64 YMMWORD PTR [rdi+2112], ymm6
	vpaddq ymm23, ymm16, ymm20
	vpsubq ymm23, ymm23, ymm18
	vmovdqa64 ymm6, ymm17
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm23
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3232]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2144]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2464]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+1888]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3744]
	vmovdqa64 ymm15, ymm19
	vmovdqu64 YMMWORD PTR [rdi+2144], ymm7
	vpaddq ymm23, ymm16, ymm20
	vpsubq ymm23, ymm23, ymm18
	vmovdqa64 ymm7, ymm17
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm23
	lea rdx, QWORD PTR [rdi+384]
	call {vg_p384_mulrm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
212:
	vmovdqu64 ymm16, YMMWORD PTR [r11+384]
	vmovdqu64 YMMWORD PTR [r11+3008], ymm16
	add r11, 32
	sub rcx, 1
	jne 212b
	vpbroadcastq ymm0, QWORD PTR [rdi+6160]
	vpbroadcastq ymm1, QWORD PTR [rdi+6192]
	vpbroadcastq ymm2, QWORD PTR [rdi+6224]
	vpbroadcastq ymm3, QWORD PTR [rdi+6256]
	vpbroadcastq ymm4, QWORD PTR [rdi+6288]
	vpbroadcastq ymm5, QWORD PTR [rdi+6320]
	vpbroadcastq ymm6, QWORD PTR [rdi+6352]
	vpbroadcastq ymm7, QWORD PTR [rdi+6384]
	movzx eax, BYTE PTR [rdi+3312]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+6416]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6448]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6480]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6512]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6544]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6576]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6608]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6640]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3313]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+6672]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6704]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6736]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6768]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6800]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6832]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6864]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6896]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3314]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+6928]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6960]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6992]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7024]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7056]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7088]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7120]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7152]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3315]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+7184]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7216]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7248]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7280]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7312]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7344]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7376]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7408]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3316]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+7440]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7472]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7504]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7536]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7568]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7600]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7632]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7664]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3317]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+7696]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7728]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7760]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7792]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7824]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7856]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7888]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7920]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3318]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+7952]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7984]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+8016]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+8048]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+8080]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+8112]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+8144]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+8176]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3520]
	vpsubq ymm9, ymm9, ymm0
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3552]
	vpsubq ymm10, ymm10, ymm1
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3584]
	vpsubq ymm11, ymm11, ymm2
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3616]
	vpsubq ymm12, ymm12, ymm3
	vmovdqu64 ymm13, YMMWORD PTR [rdi+3648]
	vpsubq ymm13, ymm13, ymm4
	vmovdqu64 ymm14, YMMWORD PTR [rdi+3680]
	vpsubq ymm14, ymm14, ymm5
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3712]
	vpsubq ymm15, ymm15, ymm6
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3744]
	vpsubq ymm16, ymm16, ymm7
	movzx eax, BYTE PTR [rdi+3319]
	kmovw k1, eax
	vpblendmq zmm0 {k1}, zmm9, zmm0
	vpblendmq zmm1 {k1}, zmm10, zmm1
	vpblendmq zmm2 {k1}, zmm11, zmm2
	vpblendmq zmm3 {k1}, zmm12, zmm3
	vpblendmq zmm4 {k1}, zmm13, zmm4
	vpblendmq zmm5 {k1}, zmm14, zmm5
	vpblendmq zmm6 {k1}, zmm15, zmm6
	vpblendmq zmm7 {k1}, zmm16, zmm7
	vmovdqu64 YMMWORD PTR [rdi+384], ymm0
	vmovdqu64 YMMWORD PTR [rdi+416], ymm1
	vmovdqu64 YMMWORD PTR [rdi+448], ymm2
	vmovdqu64 YMMWORD PTR [rdi+480], ymm3
	vmovdqu64 YMMWORD PTR [rdi+512], ymm4
	vmovdqu64 YMMWORD PTR [rdi+544], ymm5
	vmovdqu64 YMMWORD PTR [rdi+576], ymm6
	vmovdqu64 YMMWORD PTR [rdi+608], ymm7
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
213:
	vmovdqu64 ymm16, YMMWORD PTR [r11+384]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm18, YMMWORD PTR [r11+1920]
	vmovdqu64 YMMWORD PTR [r11+1920], ymm16
	vpaddq ymm20, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r11+3008], ymm20
	add r11, 32
	sub rcx, 1
	jne 213b
	vpbroadcastq ymm0, QWORD PTR [rdi+6168]
	vpbroadcastq ymm1, QWORD PTR [rdi+6200]
	vpbroadcastq ymm2, QWORD PTR [rdi+6232]
	vpbroadcastq ymm3, QWORD PTR [rdi+6264]
	vpbroadcastq ymm4, QWORD PTR [rdi+6296]
	vpbroadcastq ymm5, QWORD PTR [rdi+6328]
	vpbroadcastq ymm6, QWORD PTR [rdi+6360]
	vpbroadcastq ymm7, QWORD PTR [rdi+6392]
	movzx eax, BYTE PTR [rdi+3320]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+6424]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6456]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6488]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6520]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6552]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6584]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6616]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6648]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3321]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+6680]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6712]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6744]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6776]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6808]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6840]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6872]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6904]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3322]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+6936]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+6968]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7000]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7032]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7064]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7096]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7128]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7160]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3323]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+7192]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7224]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7256]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7288]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7320]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7352]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7384]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7416]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3324]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+7448]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7480]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7512]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7544]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7576]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7608]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7640]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7672]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3325]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+7704]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7736]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7768]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7800]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7832]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7864]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7896]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7928]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	movzx eax, BYTE PTR [rdi+3326]
	kmovw k1, eax
	vpbroadcastq ymm8, QWORD PTR [rdi+7960]
	vpblendmq zmm0 {k1}, zmm0, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+7992]
	vpblendmq zmm1 {k1}, zmm1, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+8024]
	vpblendmq zmm2 {k1}, zmm2, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+8056]
	vpblendmq zmm3 {k1}, zmm3, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+8088]
	vpblendmq zmm4 {k1}, zmm4, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+8120]
	vpblendmq zmm5 {k1}, zmm5, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+8152]
	vpblendmq zmm6 {k1}, zmm6, zmm8
	vpbroadcastq ymm8, QWORD PTR [rdi+8184]
	vpblendmq zmm7 {k1}, zmm7, zmm8
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3520]
	vpsubq ymm9, ymm9, ymm0
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3552]
	vpsubq ymm10, ymm10, ymm1
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3584]
	vpsubq ymm11, ymm11, ymm2
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3616]
	vpsubq ymm12, ymm12, ymm3
	vmovdqu64 ymm13, YMMWORD PTR [rdi+3648]
	vpsubq ymm13, ymm13, ymm4
	vmovdqu64 ymm14, YMMWORD PTR [rdi+3680]
	vpsubq ymm14, ymm14, ymm5
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3712]
	vpsubq ymm15, ymm15, ymm6
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3744]
	vpsubq ymm16, ymm16, ymm7
	movzx eax, BYTE PTR [rdi+3327]
	kmovw k1, eax
	vpblendmq zmm0 {k1}, zmm9, zmm0
	vpblendmq zmm1 {k1}, zmm10, zmm1
	vpblendmq zmm2 {k1}, zmm11, zmm2
	vpblendmq zmm3 {k1}, zmm12, zmm3
	vpblendmq zmm4 {k1}, zmm13, zmm4
	vpblendmq zmm5 {k1}, zmm14, zmm5
	vpblendmq zmm6 {k1}, zmm15, zmm6
	vpblendmq zmm7 {k1}, zmm16, zmm7
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1920]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1152]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3520]
	vmovdqa64 ymm8, ymm17
	vpaddq ymm20, ymm16, ymm0
	vmovdqa64 ymm21, ymm0
	vpsllq ymm30, ymm18, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [rdi+1152], ymm20
	vmovdqa64 ymm0, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1952]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1184]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3552]
	vmovdqa64 ymm9, ymm17
	vpaddq ymm20, ymm16, ymm1
	vmovdqa64 ymm21, ymm1
	vpsllq ymm30, ymm18, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [rdi+1184], ymm20
	vmovdqa64 ymm1, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1984]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1216]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3584]
	vmovdqa64 ymm10, ymm17
	vpaddq ymm20, ymm16, ymm2
	vmovdqa64 ymm21, ymm2
	vpsllq ymm30, ymm18, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [rdi+1216], ymm20
	vmovdqa64 ymm2, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2016]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1248]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3616]
	vmovdqa64 ymm11, ymm17
	vpaddq ymm20, ymm16, ymm3
	vmovdqa64 ymm21, ymm3
	vpsllq ymm30, ymm18, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [rdi+1248], ymm20
	vmovdqa64 ymm3, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2048]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1280]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3648]
	vmovdqa64 ymm12, ymm17
	vpaddq ymm20, ymm16, ymm4
	vmovdqa64 ymm21, ymm4
	vpsllq ymm30, ymm18, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [rdi+1280], ymm20
	vmovdqa64 ymm4, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2080]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1312]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3680]
	vmovdqa64 ymm13, ymm17
	vpaddq ymm20, ymm16, ymm5
	vmovdqa64 ymm21, ymm5
	vpsllq ymm30, ymm18, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [rdi+1312], ymm20
	vmovdqa64 ymm5, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2112]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1344]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3712]
	vmovdqa64 ymm14, ymm17
	vpaddq ymm20, ymm16, ymm6
	vmovdqa64 ymm21, ymm6
	vpsllq ymm30, ymm18, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [rdi+1344], ymm20
	vmovdqa64 ymm6, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2144]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1376]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3744]
	vmovdqa64 ymm15, ymm17
	vpaddq ymm20, ymm16, ymm7
	vmovdqa64 ymm21, ymm7
	vpsllq ymm30, ymm18, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [rdi+1376], ymm20
	vmovdqa64 ymm7, ymm21
	lea rdx, QWORD PTR [rdi+384]
	call {vg_p384_mulrm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
214:
	vmovdqu64 ymm16, YMMWORD PTR [r11+384]
	vmovdqu64 YMMWORD PTR [r11+1920], ymm16
	add r11, 32
	sub rcx, 1
	jne 214b
	lea r8, QWORD PTR [rdi+384]
	call {vg_p384_sqrmr_ifma}
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1920]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2752]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3520]
	vpxorq ymm8, ymm8, ymm8
	vpsllq ymm30, ymm0, 1
	vpaddq ymm8, ymm8, ymm30
	vmovdqa64 ymm30, ymm18
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm8, ymm8, ymm30
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm8, ymm8, ymm30
	vmovdqu64 YMMWORD PTR [rdi+1920], ymm0
	vmovdqa64 ymm0, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1952]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2784]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3552]
	vpxorq ymm9, ymm9, ymm9
	vpsllq ymm30, ymm1, 1
	vpaddq ymm9, ymm9, ymm30
	vmovdqa64 ymm30, ymm18
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm9, ymm9, ymm30
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm9, ymm9, ymm30
	vmovdqu64 YMMWORD PTR [rdi+1952], ymm1
	vmovdqa64 ymm1, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1984]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2816]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3584]
	vpxorq ymm10, ymm10, ymm10
	vpsllq ymm30, ymm2, 1
	vpaddq ymm10, ymm10, ymm30
	vmovdqa64 ymm30, ymm18
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm10, ymm10, ymm30
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm10, ymm10, ymm30
	vmovdqu64 YMMWORD PTR [rdi+1984], ymm2
	vmovdqa64 ymm2, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2016]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2848]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3616]
	vpxorq ymm11, ymm11, ymm11
	vpsllq ymm30, ymm3, 1
	vpaddq ymm11, ymm11, ymm30
	vmovdqa64 ymm30, ymm18
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm11, ymm11, ymm30
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm11, ymm11, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2016], ymm3
	vmovdqa64 ymm3, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2048]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2880]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3648]
	vpxorq ymm12, ymm12, ymm12
	vpsllq ymm30, ymm4, 1
	vpaddq ymm12, ymm12, ymm30
	vmovdqa64 ymm30, ymm18
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm12, ymm12, ymm30
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm12, ymm12, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2048], ymm4
	vmovdqa64 ymm4, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2080]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2912]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3680]
	vpxorq ymm13, ymm13, ymm13
	vpsllq ymm30, ymm5, 1
	vpaddq ymm13, ymm13, ymm30
	vmovdqa64 ymm30, ymm18
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm13, ymm13, ymm30
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm13, ymm13, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2080], ymm5
	vmovdqa64 ymm5, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2112]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2944]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3712]
	vpxorq ymm14, ymm14, ymm14
	vpsllq ymm30, ymm6, 1
	vpaddq ymm14, ymm14, ymm30
	vmovdqa64 ymm30, ymm18
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm14, ymm14, ymm30
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm14, ymm14, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2112], ymm6
	vmovdqa64 ymm6, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2144]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2976]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3744]
	vpxorq ymm15, ymm15, ymm15
	vpsllq ymm30, ymm7, 1
	vpaddq ymm15, ymm15, ymm30
	vmovdqa64 ymm30, ymm18
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm15, ymm15, ymm30
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm15, ymm15, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2144], ymm7
	vmovdqa64 ymm7, ymm16
	call {vg_p384_mulni_ifma}
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1920]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1152]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2752]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+1664]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3520]
	vmovdqa64 ymm8, ymm19
	vmovdqu64 YMMWORD PTR [rdi+1152], ymm0
	vpaddq ymm23, ymm16, ymm20
	vpsubq ymm23, ymm23, ymm18
	vmovdqa64 ymm0, ymm17
	vmovdqu64 YMMWORD PTR [rdi+1664], ymm23
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1952]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1184]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2784]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+1696]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3552]
	vmovdqa64 ymm9, ymm19
	vmovdqu64 YMMWORD PTR [rdi+1184], ymm1
	vpaddq ymm23, ymm16, ymm20
	vpsubq ymm23, ymm23, ymm18
	vmovdqa64 ymm1, ymm17
	vmovdqu64 YMMWORD PTR [rdi+1696], ymm23
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1984]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1216]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2816]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+1728]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3584]
	vmovdqa64 ymm10, ymm19
	vmovdqu64 YMMWORD PTR [rdi+1216], ymm2
	vpaddq ymm23, ymm16, ymm20
	vpsubq ymm23, ymm23, ymm18
	vmovdqa64 ymm2, ymm17
	vmovdqu64 YMMWORD PTR [rdi+1728], ymm23
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2016]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1248]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2848]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+1760]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3616]
	vmovdqa64 ymm11, ymm19
	vmovdqu64 YMMWORD PTR [rdi+1248], ymm3
	vpaddq ymm23, ymm16, ymm20
	vpsubq ymm23, ymm23, ymm18
	vmovdqa64 ymm3, ymm17
	vmovdqu64 YMMWORD PTR [rdi+1760], ymm23
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2048]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1280]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2880]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+1792]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3648]
	vmovdqa64 ymm12, ymm19
	vmovdqu64 YMMWORD PTR [rdi+1280], ymm4
	vpaddq ymm23, ymm16, ymm20
	vpsubq ymm23, ymm23, ymm18
	vmovdqa64 ymm4, ymm17
	vmovdqu64 YMMWORD PTR [rdi+1792], ymm23
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2080]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1312]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2912]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+1824]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3680]
	vmovdqa64 ymm13, ymm19
	vmovdqu64 YMMWORD PTR [rdi+1312], ymm5
	vpaddq ymm23, ymm16, ymm20
	vpsubq ymm23, ymm23, ymm18
	vmovdqa64 ymm5, ymm17
	vmovdqu64 YMMWORD PTR [rdi+1824], ymm23
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2112]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1344]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2944]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+1856]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3712]
	vmovdqa64 ymm14, ymm19
	vmovdqu64 YMMWORD PTR [rdi+1344], ymm6
	vpaddq ymm23, ymm16, ymm20
	vpsubq ymm23, ymm23, ymm18
	vmovdqa64 ymm6, ymm17
	vmovdqu64 YMMWORD PTR [rdi+1856], ymm23
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2144]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1376]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2976]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+1888]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3744]
	vmovdqa64 ymm15, ymm19
	vmovdqu64 YMMWORD PTR [rdi+1376], ymm7
	vpaddq ymm23, ymm16, ymm20
	vpsubq ymm23, ymm23, ymm18
	vmovdqa64 ymm7, ymm17
	vmovdqu64 YMMWORD PTR [rdi+1888], ymm23
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_mulrm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
215:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1152]
	vmovdqu64 ymm18, YMMWORD PTR [r11+1664]
	vmovdqu64 ymm19, YMMWORD PTR [r11+2240]
	vmovdqu64 ymm20, YMMWORD PTR [r11+3520]
	vpaddq ymm21, ymm17, ymm16
	vmovdqa64 ymm22, ymm18
	vmovdqa64 ymm30, ymm20
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm22, ymm22, ymm30
	vpsubq ymm22, ymm22, ymm19
	vmovdqu64 YMMWORD PTR [r11+1152], ymm21
	vmovdqu64 YMMWORD PTR [r11+1920], ymm22
	add r11, 32
	sub rcx, 1
	jne 215b
	lea r8, QWORD PTR [rdi+1920]
	lea r9, QWORD PTR [rdi+1920]
	call {vg_p384_mulmr_ifma}
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1920]
	vmovdqa64 ymm8, ymm16
	vmovdqu64 YMMWORD PTR [rdi+2752], ymm0
	vpxorq ymm19, ymm19, ymm19
	vpsllq ymm30, ymm0, 2
	vpaddq ymm19, ymm19, ymm30
	vmovdqa64 ymm0, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1952]
	vmovdqa64 ymm9, ymm16
	vmovdqu64 YMMWORD PTR [rdi+2784], ymm1
	vpxorq ymm19, ymm19, ymm19
	vpsllq ymm30, ymm1, 2
	vpaddq ymm19, ymm19, ymm30
	vmovdqa64 ymm1, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1984]
	vmovdqa64 ymm10, ymm16
	vmovdqu64 YMMWORD PTR [rdi+2816], ymm2
	vpxorq ymm19, ymm19, ymm19
	vpsllq ymm30, ymm2, 2
	vpaddq ymm19, ymm19, ymm30
	vmovdqa64 ymm2, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2016]
	vmovdqa64 ymm11, ymm16
	vmovdqu64 YMMWORD PTR [rdi+2848], ymm3
	vpxorq ymm19, ymm19, ymm19
	vpsllq ymm30, ymm3, 2
	vpaddq ymm19, ymm19, ymm30
	vmovdqa64 ymm3, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2048]
	vmovdqa64 ymm12, ymm16
	vmovdqu64 YMMWORD PTR [rdi+2880], ymm4
	vpxorq ymm19, ymm19, ymm19
	vpsllq ymm30, ymm4, 2
	vpaddq ymm19, ymm19, ymm30
	vmovdqa64 ymm4, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2080]
	vmovdqa64 ymm13, ymm16
	vmovdqu64 YMMWORD PTR [rdi+2912], ymm5
	vpxorq ymm19, ymm19, ymm19
	vpsllq ymm30, ymm5, 2
	vpaddq ymm19, ymm19, ymm30
	vmovdqa64 ymm5, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2112]
	vmovdqa64 ymm14, ymm16
	vmovdqu64 YMMWORD PTR [rdi+2944], ymm6
	vpxorq ymm19, ymm19, ymm19
	vpsllq ymm30, ymm6, 2
	vpaddq ymm19, ymm19, ymm30
	vmovdqa64 ymm6, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2144]
	vmovdqa64 ymm15, ymm16
	vmovdqu64 YMMWORD PTR [rdi+2976], ymm7
	vpxorq ymm19, ymm19, ymm19
	vpsllq ymm30, ymm7, 2
	vpaddq ymm19, ymm19, ymm30
	vmovdqa64 ymm7, ymm19
	call {vg_p384_mulni_ifma}
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2752]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1664]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2240]
	vpxorq ymm8, ymm8, ymm8
	vpsllq ymm30, ymm16, 2
	vpaddq ymm8, ymm8, ymm30
	vmovdqu64 YMMWORD PTR [rdi+1664], ymm0
	vpaddq ymm0, ymm18, ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2784]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1696]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2272]
	vpxorq ymm9, ymm9, ymm9
	vpsllq ymm30, ymm16, 2
	vpaddq ymm9, ymm9, ymm30
	vmovdqu64 YMMWORD PTR [rdi+1696], ymm1
	vpaddq ymm1, ymm18, ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2816]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1728]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2304]
	vpxorq ymm10, ymm10, ymm10
	vpsllq ymm30, ymm16, 2
	vpaddq ymm10, ymm10, ymm30
	vmovdqu64 YMMWORD PTR [rdi+1728], ymm2
	vpaddq ymm2, ymm18, ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2848]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1760]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2336]
	vpxorq ymm11, ymm11, ymm11
	vpsllq ymm30, ymm16, 2
	vpaddq ymm11, ymm11, ymm30
	vmovdqu64 YMMWORD PTR [rdi+1760], ymm3
	vpaddq ymm3, ymm18, ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2880]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1792]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2368]
	vpxorq ymm12, ymm12, ymm12
	vpsllq ymm30, ymm16, 2
	vpaddq ymm12, ymm12, ymm30
	vmovdqu64 YMMWORD PTR [rdi+1792], ymm4
	vpaddq ymm4, ymm18, ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2912]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1824]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2400]
	vpxorq ymm13, ymm13, ymm13
	vpsllq ymm30, ymm16, 2
	vpaddq ymm13, ymm13, ymm30
	vmovdqu64 YMMWORD PTR [rdi+1824], ymm5
	vpaddq ymm5, ymm18, ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2944]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1856]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2432]
	vpxorq ymm14, ymm14, ymm14
	vpsllq ymm30, ymm16, 2
	vpaddq ymm14, ymm14, ymm30
	vmovdqu64 YMMWORD PTR [rdi+1856], ymm6
	vpaddq ymm6, ymm18, ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2976]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1888]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2464]
	vpxorq ymm15, ymm15, ymm15
	vpsllq ymm30, ymm16, 2
	vpaddq ymm15, ymm15, ymm30
	vmovdqu64 YMMWORD PTR [rdi+1888], ymm7
	vpaddq ymm7, ymm18, ymm17
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_mulrm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
216:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1152]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm19, YMMWORD PTR [r11+3520]
	vmovdqa64 ymm20, ymm17
	vpsllq ymm30, ymm19, 1
	vpaddq ymm20, ymm20, ymm30
	vpsubq ymm20, ymm20, ymm18
	vmovdqu64 YMMWORD PTR [r11+2240], ymm16
	vmovdqu64 YMMWORD PTR [r11+384], ymm20
	add r11, 32
	sub rcx, 1
	jne 216b
	lea r8, QWORD PTR [rdi+384]
	call {vg_p384_sqrmr_ifma}
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1152]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3008]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3520]
	vpxorq ymm8, ymm8, ymm8
	vpsllq ymm30, ymm0, 1
	vpaddq ymm8, ymm8, ymm30
	vmovdqa64 ymm30, ymm19
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm8, ymm8, ymm30
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm8, ymm8, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2752], ymm0
	vmovdqa64 ymm0, ymm17
	vpsllq ymm30, ymm19, 1
	vpaddq ymm0, ymm0, ymm30
	vpsubq ymm0, ymm0, ymm18
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1184]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3040]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3552]
	vpxorq ymm9, ymm9, ymm9
	vpsllq ymm30, ymm1, 1
	vpaddq ymm9, ymm9, ymm30
	vmovdqa64 ymm30, ymm19
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm9, ymm9, ymm30
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm9, ymm9, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2784], ymm1
	vmovdqa64 ymm1, ymm17
	vpsllq ymm30, ymm19, 1
	vpaddq ymm1, ymm1, ymm30
	vpsubq ymm1, ymm1, ymm18
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1216]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3072]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3584]
	vpxorq ymm10, ymm10, ymm10
	vpsllq ymm30, ymm2, 1
	vpaddq ymm10, ymm10, ymm30
	vmovdqa64 ymm30, ymm19
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm10, ymm10, ymm30
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm10, ymm10, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2816], ymm2
	vmovdqa64 ymm2, ymm17
	vpsllq ymm30, ymm19, 1
	vpaddq ymm2, ymm2, ymm30
	vpsubq ymm2, ymm2, ymm18
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1248]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3104]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3616]
	vpxorq ymm11, ymm11, ymm11
	vpsllq ymm30, ymm3, 1
	vpaddq ymm11, ymm11, ymm30
	vmovdqa64 ymm30, ymm19
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm11, ymm11, ymm30
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm11, ymm11, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2848], ymm3
	vmovdqa64 ymm3, ymm17
	vpsllq ymm30, ymm19, 1
	vpaddq ymm3, ymm3, ymm30
	vpsubq ymm3, ymm3, ymm18
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1280]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3136]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3648]
	vpxorq ymm12, ymm12, ymm12
	vpsllq ymm30, ymm4, 1
	vpaddq ymm12, ymm12, ymm30
	vmovdqa64 ymm30, ymm19
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm12, ymm12, ymm30
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm12, ymm12, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2880], ymm4
	vmovdqa64 ymm4, ymm17
	vpsllq ymm30, ymm19, 1
	vpaddq ymm4, ymm4, ymm30
	vpsubq ymm4, ymm4, ymm18
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1312]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3168]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3680]
	vpxorq ymm13, ymm13, ymm13
	vpsllq ymm30, ymm5, 1
	vpaddq ymm13, ymm13, ymm30
	vmovdqa64 ymm30, ymm19
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm13, ymm13, ymm30
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm13, ymm13, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2912], ymm5
	vmovdqa64 ymm5, ymm17
	vpsllq ymm30, ymm19, 1
	vpaddq ymm5, ymm5, ymm30
	vpsubq ymm5, ymm5, ymm18
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1344]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3200]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3712]
	vpxorq ymm14, ymm14, ymm14
	vpsllq ymm30, ymm6, 1
	vpaddq ymm14, ymm14, ymm30
	vmovdqa64 ymm30, ymm19
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm14, ymm14, ymm30
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm14, ymm14, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2944], ymm6
	vmovdqa64 ymm6, ymm17
	vpsllq ymm30, ymm19, 1
	vpaddq ymm6, ymm6, ymm30
	vpsubq ymm6, ymm6, ymm18
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1376]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3232]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3744]
	vpxorq ymm15, ymm15, ymm15
	vpsllq ymm30, ymm7, 1
	vpaddq ymm15, ymm15, ymm30
	vmovdqa64 ymm30, ymm19
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm15, ymm15, ymm30
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm15, ymm15, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2976], ymm7
	vmovdqa64 ymm7, ymm17
	vpsllq ymm30, ymm19, 1
	vpaddq ymm7, ymm7, ymm30
	vpsubq ymm7, ymm7, ymm18
	call {vg_p384_mulni_ifma}
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1664]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1152]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3008]
	vmovdqa64 ymm8, ymm16
	vmovdqu64 YMMWORD PTR [rdi+1152], ymm0
	vpaddq ymm0, ymm18, ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1696]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1184]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3040]
	vmovdqa64 ymm9, ymm16
	vmovdqu64 YMMWORD PTR [rdi+1184], ymm1
	vpaddq ymm1, ymm18, ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1728]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1216]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3072]
	vmovdqa64 ymm10, ymm16
	vmovdqu64 YMMWORD PTR [rdi+1216], ymm2
	vpaddq ymm2, ymm18, ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1760]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1248]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3104]
	vmovdqa64 ymm11, ymm16
	vmovdqu64 YMMWORD PTR [rdi+1248], ymm3
	vpaddq ymm3, ymm18, ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1792]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1280]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3136]
	vmovdqa64 ymm12, ymm16
	vmovdqu64 YMMWORD PTR [rdi+1280], ymm4
	vpaddq ymm4, ymm18, ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1824]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1312]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3168]
	vmovdqa64 ymm13, ymm16
	vmovdqu64 YMMWORD PTR [rdi+1312], ymm5
	vpaddq ymm5, ymm18, ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1856]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1344]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3200]
	vmovdqa64 ymm14, ymm16
	vmovdqu64 YMMWORD PTR [rdi+1344], ymm6
	vpaddq ymm6, ymm18, ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1888]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1376]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3232]
	vmovdqa64 ymm15, ymm16
	vmovdqu64 YMMWORD PTR [rdi+1376], ymm7
	vpaddq ymm7, ymm18, ymm17
	lea rdx, QWORD PTR [rdi+3008]
	call {vg_p384_mulrm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
217:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3008]
	vmovdqu64 YMMWORD PTR [r11+1664], ymm16
	add r11, 32
	sub rcx, 1
	jne 217b
	lea r8, QWORD PTR [rdi+1920]
	lea r9, QWORD PTR [rdi+2496]
	lea rdx, QWORD PTR [rdi+1920]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
218:
	vmovdqu64 ymm16, YMMWORD PTR [r11+1920]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1664]
	vmovdqu64 ymm18, YMMWORD PTR [r11+1152]
	vmovdqu64 ymm19, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm20, YMMWORD PTR [r11+2240]
	vmovdqu64 ymm21, YMMWORD PTR [r11+3520]
	vmovdqu64 ymm22, YMMWORD PTR [r11+896]
	vpxorq ymm23, ymm23, ymm23
	vpsllq ymm30, ymm16, 1
	vpaddq ymm23, ymm23, ymm30
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm19, ymm21
	vpsubq ymm25, ymm25, ymm20
	vpaddq ymm26, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r11+2496], ymm23
	vmovdqu64 YMMWORD PTR [r11+3008], ymm24
	vmovdqu64 YMMWORD PTR [r11+1152], ymm25
	vmovdqu64 YMMWORD PTR [r11+1664], ymm26
	add r11, 32
	sub rcx, 1
	jne 218b
	lea r8, QWORD PTR [rdi+2496]
	lea r9, QWORD PTR [rdi+3008]
	lea rdx, QWORD PTR [rdi+2496]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
219:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2496]
	vmovdqu64 YMMWORD PTR [r11+1920], ymm16
	add r11, 32
	sub rcx, 1
	jne 219b
	ret
	.p2align 6
