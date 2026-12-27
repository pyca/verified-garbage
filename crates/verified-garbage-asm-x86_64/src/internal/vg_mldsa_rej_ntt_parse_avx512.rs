// Prototype (bench/ branch only, unproven): ML-DSA matrix parsing 64 candidates at a time while all are accepted.
#![allow(dead_code)]

#[repr(C, align(64))]
pub(crate) struct Idx(pub [u16; 32]);
pub(crate) static PARSE64_IDX: Idx = Idx([0,1,1,2,3,4,4,5,6,7,7,8,9,10,10,11,12,13,13,14,15,16,16,17,18,19,19,20,21,22,22,23]);

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_mldsa_rej_ntt_parse_avx512() {
    core::arch::naked_asm!(
        r#"	mov r9, r15
	mov r15, rsi
	mov rsi, rdi
	mov edi, 0
	mov r10d, 0
	mov r8d, 1
	lea r11, [rip + {VG_MLDSA_PARSE16_TBL}]
	vmovdqu32 zmm5, ZMMWORD PTR [r11]
	vmovdqu32 zmm6, ZMMWORD PTR [r11+64]
	vshufi32x4 zmm2, zmm6, zmm6, 0
	vshufi32x4 zmm3, zmm6, zmm6, 85
	vshufi32x4 zmm4, zmm6, zmm6, 170
	vshufi32x4 zmm6, zmm6, zmm6, 255
	lea r11, [rip + {IDX}]
	vmovdqu32 zmm16, ZMMWORD PTR [r11]
	mov rax, 0x0000000800000000
	vpbroadcastq zmm17, rax
	mov eax, 0x7fffff
	vpbroadcastd zmm18, eax
	mov eax, 8380417
	vpbroadcastd zmm19, eax
30:
	cmp rdi, 192
	ja 31f
	vmovdqu32 zmm20, ZMMWORD PTR [rsi]
	vmovdqu32 zmm21, ZMMWORD PTR [rsi+48]
	vmovdqu32 zmm22, ZMMWORD PTR [rsi+96]
	vmovdqu32 zmm23, ZMMWORD PTR [rsi+144]
	vpermw zmm20, zmm16, zmm20
	vpermw zmm21, zmm16, zmm21
	vpermw zmm22, zmm16, zmm22
	vpermw zmm23, zmm16, zmm23
	vpsrlvd zmm20, zmm20, zmm17
	vpsrlvd zmm21, zmm21, zmm17
	vpsrlvd zmm22, zmm22, zmm17
	vpsrlvd zmm23, zmm23, zmm17
	vpandd zmm20, zmm20, zmm18
	vpandd zmm21, zmm21, zmm18
	vpandd zmm22, zmm22, zmm18
	vpandd zmm23, zmm23, zmm18
	vmovdqu32 ZMMWORD PTR [r15+rdi*4], zmm20
	vmovdqu32 ZMMWORD PTR [r15+rdi*4+64], zmm21
	vmovdqu32 ZMMWORD PTR [r15+rdi*4+128], zmm22
	vmovdqu32 ZMMWORD PTR [r15+rdi*4+192], zmm23
	vpcmpud k2, zmm20, zmm19, 1
	vpcmpud k3, zmm21, zmm19, 1
	vpcmpud k4, zmm22, zmm19, 1
	vpcmpud k5, zmm23, zmm19, 1
	kandw k2, k2, k3
	kandw k4, k4, k5
	kandw k2, k2, k4
	kortestw k2, k2
	jnc 31f
	add rdi, 64
	add rsi, 192
	jmp 30b
31:
	cmp rdi, 256
	je 24f
20:
21:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpermw zmm0, zmm5, zmm0
	vpshufb zmm0, zmm0, zmm2
	vpandq zmm0, zmm0, zmm3
	vpsubd zmm1, zmm0, zmm4
	vpcmpuw k1, zmm1, zmm6, 1
	kmovd eax, k1
	vmovdqu32 ZMMWORD PTR [r15+rdi*4], zmm0
	add rdi, 16
	add rsi, 48
	mov rcx, rax
	cmp rdi, 241
	cmovae rcx, r8
	test rcx, rcx
	je 21b
	test rax, rax
	je 22f
	bsf rax, rax
	shr rax, 1
	add rdi, rax
	sub rdi, 16
	lea rax, QWORD PTR [rax+rax*2+3]
	add rsi, rax
	sub rsi, 48
	add r10, 1
22:
	cmp r10, 18
	ja 23f
	cmp rdi, 240
23:
	jbe 20b
	cmp rdi, 256
	je 24f
	mov ecx, 280
	sub rcx, r10
	sub rcx, rdi
25:
	movzx eax, BYTE PTR [rsi]
	movzx edx, BYTE PTR [rsi+1]
	movzx r8d, BYTE PTR [rsi+2]
	and r8d, 127
	ror r8d, 16
	ror edx, 24
	add r8d, edx
	add r8d, eax
	cmp rdi, 256
	jb 26f
	jmp 27f
26:
	cmp r8d, 8380417
	jb 28f
	jmp 29f
28:
	mov DWORD PTR [r15+rdi*4], r8d
	add rdi, 1
29:
27:
	add rsi, 3
	sub rcx, 1
	je 210f
	cmp rdi, 256
210:
	jne 25b
24:
	mov rax, rdi
	shr rax, 8
	mov r15, r9
	vzeroupper
	ret
	.p2align 6"#,
        VG_MLDSA_PARSE16_TBL = sym crate::consts::VG_MLDSA_PARSE16_TBL,
        IDX = sym PARSE64_IDX,
    )
}
