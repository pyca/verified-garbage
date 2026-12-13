// The functions of `src/internal/vg_p384_hcomb4_step_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_hcomb4_step_avx2:
	sub rbx, 16
	call {vg_p384_hcomb_point_avx2}
	add rbx, 16
	vmovdqu ymm8, YMMWORD PTR [rdi+2240]
	vmovdqu YMMWORD PTR [rdi+4864], ymm8
	vmovdqu ymm8, YMMWORD PTR [rdi+2272]
	vmovdqu YMMWORD PTR [rdi+4896], ymm8
	vmovdqu ymm8, YMMWORD PTR [rdi+2304]
	vmovdqu YMMWORD PTR [rdi+4928], ymm8
	vmovdqu ymm8, YMMWORD PTR [rdi+2336]
	vmovdqu YMMWORD PTR [rdi+4960], ymm8
	vmovdqu ymm8, YMMWORD PTR [rdi+2368]
	vmovdqu YMMWORD PTR [rdi+4992], ymm8
	vmovdqu ymm8, YMMWORD PTR [rdi+2400]
	vmovdqu YMMWORD PTR [rdi+5024], ymm8
	vmovdqu ymm8, YMMWORD PTR [rdi+2432]
	vmovdqu YMMWORD PTR [rdi+5056], ymm8
	vmovdqu ymm8, YMMWORD PTR [rdi+2464]
	vmovdqu YMMWORD PTR [rdi+5088], ymm8
	call {vg_p384_hcomb_point_avx2}
	vmovdqu ymm8, YMMWORD PTR [rdi+2240]
	vbroadcasti128 ymm15, XMMWORD PTR [rdi+4864]
	vpblendd ymm9, ymm8, ymm15, 240
	vmovdqu YMMWORD PTR [rdi+992], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+2496]
	vbroadcasti128 ymm15, XMMWORD PTR [rdi+2752]
	vpblendd ymm0, ymm10, ymm15, 240
	vmovdqu ymm8, YMMWORD PTR [rdi+2272]
	vbroadcasti128 ymm15, XMMWORD PTR [rdi+4896]
	vpblendd ymm9, ymm8, ymm15, 240
	vmovdqu YMMWORD PTR [rdi+1024], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+2528]
	vbroadcasti128 ymm15, XMMWORD PTR [rdi+2784]
	vpblendd ymm1, ymm10, ymm15, 240
	vmovdqu ymm8, YMMWORD PTR [rdi+2304]
	vbroadcasti128 ymm15, XMMWORD PTR [rdi+4928]
	vpblendd ymm9, ymm8, ymm15, 240
	vmovdqu YMMWORD PTR [rdi+1056], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+2560]
	vbroadcasti128 ymm15, XMMWORD PTR [rdi+2816]
	vpblendd ymm2, ymm10, ymm15, 240
	vmovdqu ymm8, YMMWORD PTR [rdi+2336]
	vbroadcasti128 ymm15, XMMWORD PTR [rdi+4960]
	vpblendd ymm9, ymm8, ymm15, 240
	vmovdqu YMMWORD PTR [rdi+1088], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+2592]
	vbroadcasti128 ymm15, XMMWORD PTR [rdi+2848]
	vpblendd ymm3, ymm10, ymm15, 240
	vmovdqu ymm8, YMMWORD PTR [rdi+2368]
	vbroadcasti128 ymm15, XMMWORD PTR [rdi+4992]
	vpblendd ymm9, ymm8, ymm15, 240
	vmovdqu YMMWORD PTR [rdi+1120], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+2624]
	vbroadcasti128 ymm15, XMMWORD PTR [rdi+2880]
	vpblendd ymm4, ymm10, ymm15, 240
	vmovdqu ymm8, YMMWORD PTR [rdi+2400]
	vbroadcasti128 ymm15, XMMWORD PTR [rdi+5024]
	vpblendd ymm9, ymm8, ymm15, 240
	vmovdqu YMMWORD PTR [rdi+1152], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+2656]
	vbroadcasti128 ymm15, XMMWORD PTR [rdi+2912]
	vpblendd ymm5, ymm10, ymm15, 240
	vmovdqu ymm8, YMMWORD PTR [rdi+2432]
	vbroadcasti128 ymm15, XMMWORD PTR [rdi+5056]
	vpblendd ymm9, ymm8, ymm15, 240
	vmovdqu YMMWORD PTR [rdi+1184], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+2688]
	vbroadcasti128 ymm15, XMMWORD PTR [rdi+2944]
	vpblendd ymm6, ymm10, ymm15, 240
	vmovdqu ymm8, YMMWORD PTR [rdi+2464]
	vbroadcasti128 ymm15, XMMWORD PTR [rdi+5088]
	vpblendd ymm9, ymm8, ymm15, 240
	vmovdqu YMMWORD PTR [rdi+1216], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+2720]
	vbroadcasti128 ymm15, XMMWORD PTR [rdi+2976]
	vpblendd ymm7, ymm10, ymm15, 240
	call {vg_p384_mul4n_avx2}
	vbroadcasti128 ymm8, XMMWORD PTR [rdi+2512]
	vmovdqu ymm15, YMMWORD PTR [rdi+2752]
	vpblendd ymm8, ymm8, ymm15, 240
	vpshufd ymm8, ymm8, 78
	vpsubq ymm0, ymm0, ymm8
	vmovdqu YMMWORD PTR [rdi+3008], ymm0
	vmovdqu YMMWORD PTR [rdi+992], ymm0
	vbroadcasti128 ymm8, XMMWORD PTR [rdi+2544]
	vmovdqu ymm15, YMMWORD PTR [rdi+2784]
	vpblendd ymm8, ymm8, ymm15, 240
	vpshufd ymm8, ymm8, 78
	vpsubq ymm1, ymm1, ymm8
	vmovdqu YMMWORD PTR [rdi+3040], ymm1
	vmovdqu YMMWORD PTR [rdi+1024], ymm1
	vbroadcasti128 ymm8, XMMWORD PTR [rdi+2576]
	vmovdqu ymm15, YMMWORD PTR [rdi+2816]
	vpblendd ymm8, ymm8, ymm15, 240
	vpshufd ymm8, ymm8, 78
	vpsubq ymm2, ymm2, ymm8
	vmovdqu YMMWORD PTR [rdi+3072], ymm2
	vmovdqu YMMWORD PTR [rdi+1056], ymm2
	vbroadcasti128 ymm8, XMMWORD PTR [rdi+2608]
	vmovdqu ymm15, YMMWORD PTR [rdi+2848]
	vpblendd ymm8, ymm8, ymm15, 240
	vpshufd ymm8, ymm8, 78
	vpsubq ymm3, ymm3, ymm8
	vmovdqu YMMWORD PTR [rdi+3104], ymm3
	vmovdqu YMMWORD PTR [rdi+1088], ymm3
	vbroadcasti128 ymm8, XMMWORD PTR [rdi+2640]
	vmovdqu ymm15, YMMWORD PTR [rdi+2880]
	vpblendd ymm8, ymm8, ymm15, 240
	vpshufd ymm8, ymm8, 78
	vpsubq ymm4, ymm4, ymm8
	vmovdqu YMMWORD PTR [rdi+3136], ymm4
	vmovdqu YMMWORD PTR [rdi+1120], ymm4
	vbroadcasti128 ymm8, XMMWORD PTR [rdi+2672]
	vmovdqu ymm15, YMMWORD PTR [rdi+2912]
	vpblendd ymm8, ymm8, ymm15, 240
	vpshufd ymm8, ymm8, 78
	vpsubq ymm5, ymm5, ymm8
	vmovdqu YMMWORD PTR [rdi+3168], ymm5
	vmovdqu YMMWORD PTR [rdi+1152], ymm5
	vbroadcasti128 ymm8, XMMWORD PTR [rdi+2704]
	vmovdqu ymm15, YMMWORD PTR [rdi+2944]
	vpblendd ymm8, ymm8, ymm15, 240
	vpshufd ymm8, ymm8, 78
	vpsubq ymm6, ymm6, ymm8
	vmovdqu YMMWORD PTR [rdi+3200], ymm6
	vmovdqu YMMWORD PTR [rdi+1184], ymm6
	vbroadcasti128 ymm8, XMMWORD PTR [rdi+2736]
	vmovdqu ymm15, YMMWORD PTR [rdi+2976]
	vpblendd ymm8, ymm8, ymm15, 240
	vpshufd ymm8, ymm8, 78
	vpsubq ymm7, ymm7, ymm8
	vmovdqu YMMWORD PTR [rdi+3232], ymm7
	vmovdqu YMMWORD PTR [rdi+1216], ymm7
	call {vg_p384_mul4n_avx2}
	vmovdqu YMMWORD PTR [rdi+4096], ymm0
	vpermq ymm8, ymm0, 128
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vmovdqu ymm15, YMMWORD PTR [rdi+2496]
	vpermq ymm9, ymm15, 12
	vmovdqu ymm15, YMMWORD PTR [rdi+3008]
	vpermq ymm10, ymm15, 128
	vpblendd ymm0, ymm10, ymm9, 60
	vmovdqu YMMWORD PTR [rdi+4128], ymm1
	vpermq ymm8, ymm1, 128
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vmovdqu ymm15, YMMWORD PTR [rdi+2528]
	vpermq ymm9, ymm15, 12
	vmovdqu ymm15, YMMWORD PTR [rdi+3040]
	vpermq ymm10, ymm15, 128
	vpblendd ymm1, ymm10, ymm9, 60
	vmovdqu YMMWORD PTR [rdi+4160], ymm2
	vpermq ymm8, ymm2, 128
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vmovdqu ymm15, YMMWORD PTR [rdi+2560]
	vpermq ymm9, ymm15, 12
	vmovdqu ymm15, YMMWORD PTR [rdi+3072]
	vpermq ymm10, ymm15, 128
	vpblendd ymm2, ymm10, ymm9, 60
	vmovdqu YMMWORD PTR [rdi+4192], ymm3
	vpermq ymm8, ymm3, 128
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vmovdqu ymm15, YMMWORD PTR [rdi+2592]
	vpermq ymm9, ymm15, 12
	vmovdqu ymm15, YMMWORD PTR [rdi+3104]
	vpermq ymm10, ymm15, 128
	vpblendd ymm3, ymm10, ymm9, 60
	vmovdqu YMMWORD PTR [rdi+4224], ymm4
	vpermq ymm8, ymm4, 128
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vmovdqu ymm15, YMMWORD PTR [rdi+2624]
	vpermq ymm9, ymm15, 12
	vmovdqu ymm15, YMMWORD PTR [rdi+3136]
	vpermq ymm10, ymm15, 128
	vpblendd ymm4, ymm10, ymm9, 60
	vmovdqu YMMWORD PTR [rdi+4256], ymm5
	vpermq ymm8, ymm5, 128
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vmovdqu ymm15, YMMWORD PTR [rdi+2656]
	vpermq ymm9, ymm15, 12
	vmovdqu ymm15, YMMWORD PTR [rdi+3168]
	vpermq ymm10, ymm15, 128
	vpblendd ymm5, ymm10, ymm9, 60
	vmovdqu YMMWORD PTR [rdi+4288], ymm6
	vpermq ymm8, ymm6, 128
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vmovdqu ymm15, YMMWORD PTR [rdi+2688]
	vpermq ymm9, ymm15, 12
	vmovdqu ymm15, YMMWORD PTR [rdi+3200]
	vpermq ymm10, ymm15, 128
	vpblendd ymm6, ymm10, ymm9, 60
	vmovdqu YMMWORD PTR [rdi+4320], ymm7
	vpermq ymm8, ymm7, 128
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	vmovdqu ymm15, YMMWORD PTR [rdi+2720]
	vpermq ymm9, ymm15, 12
	vmovdqu ymm15, YMMWORD PTR [rdi+3232]
	vpermq ymm10, ymm15, 128
	vpblendd ymm7, ymm10, ymm9, 60
	call {vg_p384_mul4n_avx2}
	vmovdqu YMMWORD PTR [rdi+4352], ymm0
	vpermq ymm8, ymm0, 85
	vpermq ymm9, ymm0, 0
	vpbroadcastq ymm10, QWORD PTR [rdi+4104]
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm11, ymm8, ymm10
	vpbroadcastq ymm12, QWORD PTR [rdi+4112]
	vpblendd ymm12, ymm12, ymm9, 240
	vmovdqu YMMWORD PTR [rdi+992], ymm12
	vmovdqu ymm15, YMMWORD PTR [rdi+2752]
	vpermq ymm13, ymm15, 3
	vmovdqu ymm15, YMMWORD PTR [rdi+2496]
	vpermq ymm14, ymm15, 144
	vpermq ymm9, ymm0, 170
	vpblendd ymm9, ymm9, ymm11, 12
	vpblendd ymm9, ymm9, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2496], ymm9
	vpblendd ymm0, ymm13, ymm14, 240
	vmovdqu YMMWORD PTR [rdi+4384], ymm1
	vpermq ymm8, ymm1, 85
	vpermq ymm9, ymm1, 0
	vpbroadcastq ymm10, QWORD PTR [rdi+4136]
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm11, ymm8, ymm10
	vpbroadcastq ymm12, QWORD PTR [rdi+4144]
	vpblendd ymm12, ymm12, ymm9, 240
	vmovdqu YMMWORD PTR [rdi+1024], ymm12
	vmovdqu ymm15, YMMWORD PTR [rdi+2784]
	vpermq ymm13, ymm15, 3
	vmovdqu ymm15, YMMWORD PTR [rdi+2528]
	vpermq ymm14, ymm15, 144
	vpermq ymm9, ymm1, 170
	vpblendd ymm9, ymm9, ymm11, 12
	vpblendd ymm9, ymm9, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2528], ymm9
	vpblendd ymm1, ymm13, ymm14, 240
	vmovdqu YMMWORD PTR [rdi+4416], ymm2
	vpermq ymm8, ymm2, 85
	vpermq ymm9, ymm2, 0
	vpbroadcastq ymm10, QWORD PTR [rdi+4168]
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm11, ymm8, ymm10
	vpbroadcastq ymm12, QWORD PTR [rdi+4176]
	vpblendd ymm12, ymm12, ymm9, 240
	vmovdqu YMMWORD PTR [rdi+1056], ymm12
	vmovdqu ymm15, YMMWORD PTR [rdi+2816]
	vpermq ymm13, ymm15, 3
	vmovdqu ymm15, YMMWORD PTR [rdi+2560]
	vpermq ymm14, ymm15, 144
	vpermq ymm9, ymm2, 170
	vpblendd ymm9, ymm9, ymm11, 12
	vpblendd ymm9, ymm9, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2560], ymm9
	vpblendd ymm2, ymm13, ymm14, 240
	vmovdqu YMMWORD PTR [rdi+4448], ymm3
	vpermq ymm8, ymm3, 85
	vpermq ymm9, ymm3, 0
	vpbroadcastq ymm10, QWORD PTR [rdi+4200]
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm11, ymm8, ymm10
	vpbroadcastq ymm12, QWORD PTR [rdi+4208]
	vpblendd ymm12, ymm12, ymm9, 240
	vmovdqu YMMWORD PTR [rdi+1088], ymm12
	vmovdqu ymm15, YMMWORD PTR [rdi+2848]
	vpermq ymm13, ymm15, 3
	vmovdqu ymm15, YMMWORD PTR [rdi+2592]
	vpermq ymm14, ymm15, 144
	vpermq ymm9, ymm3, 170
	vpblendd ymm9, ymm9, ymm11, 12
	vpblendd ymm9, ymm9, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2592], ymm9
	vpblendd ymm3, ymm13, ymm14, 240
	vmovdqu YMMWORD PTR [rdi+4480], ymm4
	vpermq ymm8, ymm4, 85
	vpermq ymm9, ymm4, 0
	vpbroadcastq ymm10, QWORD PTR [rdi+4232]
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm11, ymm8, ymm10
	vpbroadcastq ymm12, QWORD PTR [rdi+4240]
	vpblendd ymm12, ymm12, ymm9, 240
	vmovdqu YMMWORD PTR [rdi+1120], ymm12
	vmovdqu ymm15, YMMWORD PTR [rdi+2880]
	vpermq ymm13, ymm15, 3
	vmovdqu ymm15, YMMWORD PTR [rdi+2624]
	vpermq ymm14, ymm15, 144
	vpermq ymm9, ymm4, 170
	vpblendd ymm9, ymm9, ymm11, 12
	vpblendd ymm9, ymm9, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2624], ymm9
	vpblendd ymm4, ymm13, ymm14, 240
	vmovdqu YMMWORD PTR [rdi+4512], ymm5
	vpermq ymm8, ymm5, 85
	vpermq ymm9, ymm5, 0
	vpbroadcastq ymm10, QWORD PTR [rdi+4264]
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm11, ymm8, ymm10
	vpbroadcastq ymm12, QWORD PTR [rdi+4272]
	vpblendd ymm12, ymm12, ymm9, 240
	vmovdqu YMMWORD PTR [rdi+1152], ymm12
	vmovdqu ymm15, YMMWORD PTR [rdi+2912]
	vpermq ymm13, ymm15, 3
	vmovdqu ymm15, YMMWORD PTR [rdi+2656]
	vpermq ymm14, ymm15, 144
	vpermq ymm9, ymm5, 170
	vpblendd ymm9, ymm9, ymm11, 12
	vpblendd ymm9, ymm9, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2656], ymm9
	vpblendd ymm5, ymm13, ymm14, 240
	vmovdqu YMMWORD PTR [rdi+4544], ymm6
	vpermq ymm8, ymm6, 85
	vpermq ymm9, ymm6, 0
	vpbroadcastq ymm10, QWORD PTR [rdi+4296]
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm11, ymm8, ymm10
	vpbroadcastq ymm12, QWORD PTR [rdi+4304]
	vpblendd ymm12, ymm12, ymm9, 240
	vmovdqu YMMWORD PTR [rdi+1184], ymm12
	vmovdqu ymm15, YMMWORD PTR [rdi+2944]
	vpermq ymm13, ymm15, 3
	vmovdqu ymm15, YMMWORD PTR [rdi+2688]
	vpermq ymm14, ymm15, 144
	vpermq ymm9, ymm6, 170
	vpblendd ymm9, ymm9, ymm11, 12
	vpblendd ymm9, ymm9, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2688], ymm9
	vpblendd ymm6, ymm13, ymm14, 240
	vmovdqu YMMWORD PTR [rdi+4576], ymm7
	vpermq ymm8, ymm7, 85
	vpermq ymm9, ymm7, 0
	vpbroadcastq ymm10, QWORD PTR [rdi+4328]
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm11, ymm8, ymm10
	vpbroadcastq ymm12, QWORD PTR [rdi+4336]
	vpblendd ymm12, ymm12, ymm9, 240
	vmovdqu YMMWORD PTR [rdi+1216], ymm12
	vmovdqu ymm15, YMMWORD PTR [rdi+2976]
	vpermq ymm13, ymm15, 3
	vmovdqu ymm15, YMMWORD PTR [rdi+2720]
	vpermq ymm14, ymm15, 144
	vpermq ymm9, ymm7, 170
	vpblendd ymm9, ymm9, ymm11, 12
	vpblendd ymm9, ymm9, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2720], ymm9
	vpblendd ymm7, ymm13, ymm14, 240
	call {vg_p384_mul4n_avx2}
	vpbroadcastq ymm10, QWORD PTR [rdi+4120]
	vpbroadcastq ymm9, QWORD PTR [rdi+4376]
	vpermq ymm8, ymm0, 0
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm11, ymm8, ymm10
	vmovdqu ymm15, YMMWORD PTR [rdi+3008]
	vpermq ymm12, ymm15, 193
	vmovdqu ymm15, YMMWORD PTR [rdi+2752]
	vpblendd ymm12, ymm12, ymm15, 60
	vpbroadcastq ymm13, QWORD PTR [rdi+2504]
	vpblendd ymm13, ymm9, ymm13, 3
	vpblendd ymm13, ymm13, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+992], ymm13
	vpermq ymm14, ymm0, 85
	vpblendd ymm14, ymm14, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2752], ymm14
	vpermq ymm8, ymm0, 56
	vmovdqu ymm15, YMMWORD PTR [rdi+2496]
	vpblendd ymm8, ymm8, ymm15, 195
	vmovdqu YMMWORD PTR [rdi+2496], ymm8
	vmovdqa ymm0, ymm12
	vpbroadcastq ymm10, QWORD PTR [rdi+4152]
	vpbroadcastq ymm9, QWORD PTR [rdi+4408]
	vpermq ymm8, ymm1, 0
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm11, ymm8, ymm10
	vmovdqu ymm15, YMMWORD PTR [rdi+3040]
	vpermq ymm12, ymm15, 193
	vmovdqu ymm15, YMMWORD PTR [rdi+2784]
	vpblendd ymm12, ymm12, ymm15, 60
	vpbroadcastq ymm13, QWORD PTR [rdi+2536]
	vpblendd ymm13, ymm9, ymm13, 3
	vpblendd ymm13, ymm13, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1024], ymm13
	vpermq ymm14, ymm1, 85
	vpblendd ymm14, ymm14, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2784], ymm14
	vpermq ymm8, ymm1, 56
	vmovdqu ymm15, YMMWORD PTR [rdi+2528]
	vpblendd ymm8, ymm8, ymm15, 195
	vmovdqu YMMWORD PTR [rdi+2528], ymm8
	vmovdqa ymm1, ymm12
	vpbroadcastq ymm10, QWORD PTR [rdi+4184]
	vpbroadcastq ymm9, QWORD PTR [rdi+4440]
	vpermq ymm8, ymm2, 0
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm11, ymm8, ymm10
	vmovdqu ymm15, YMMWORD PTR [rdi+3072]
	vpermq ymm12, ymm15, 193
	vmovdqu ymm15, YMMWORD PTR [rdi+2816]
	vpblendd ymm12, ymm12, ymm15, 60
	vpbroadcastq ymm13, QWORD PTR [rdi+2568]
	vpblendd ymm13, ymm9, ymm13, 3
	vpblendd ymm13, ymm13, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1056], ymm13
	vpermq ymm14, ymm2, 85
	vpblendd ymm14, ymm14, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2816], ymm14
	vpermq ymm8, ymm2, 56
	vmovdqu ymm15, YMMWORD PTR [rdi+2560]
	vpblendd ymm8, ymm8, ymm15, 195
	vmovdqu YMMWORD PTR [rdi+2560], ymm8
	vmovdqa ymm2, ymm12
	vpbroadcastq ymm10, QWORD PTR [rdi+4216]
	vpbroadcastq ymm9, QWORD PTR [rdi+4472]
	vpermq ymm8, ymm3, 0
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm11, ymm8, ymm10
	vmovdqu ymm15, YMMWORD PTR [rdi+3104]
	vpermq ymm12, ymm15, 193
	vmovdqu ymm15, YMMWORD PTR [rdi+2848]
	vpblendd ymm12, ymm12, ymm15, 60
	vpbroadcastq ymm13, QWORD PTR [rdi+2600]
	vpblendd ymm13, ymm9, ymm13, 3
	vpblendd ymm13, ymm13, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1088], ymm13
	vpermq ymm14, ymm3, 85
	vpblendd ymm14, ymm14, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2848], ymm14
	vpermq ymm8, ymm3, 56
	vmovdqu ymm15, YMMWORD PTR [rdi+2592]
	vpblendd ymm8, ymm8, ymm15, 195
	vmovdqu YMMWORD PTR [rdi+2592], ymm8
	vmovdqa ymm3, ymm12
	vpbroadcastq ymm10, QWORD PTR [rdi+4248]
	vpbroadcastq ymm9, QWORD PTR [rdi+4504]
	vpermq ymm8, ymm4, 0
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm11, ymm8, ymm10
	vmovdqu ymm15, YMMWORD PTR [rdi+3136]
	vpermq ymm12, ymm15, 193
	vmovdqu ymm15, YMMWORD PTR [rdi+2880]
	vpblendd ymm12, ymm12, ymm15, 60
	vpbroadcastq ymm13, QWORD PTR [rdi+2632]
	vpblendd ymm13, ymm9, ymm13, 3
	vpblendd ymm13, ymm13, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1120], ymm13
	vpermq ymm14, ymm4, 85
	vpblendd ymm14, ymm14, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2880], ymm14
	vpermq ymm8, ymm4, 56
	vmovdqu ymm15, YMMWORD PTR [rdi+2624]
	vpblendd ymm8, ymm8, ymm15, 195
	vmovdqu YMMWORD PTR [rdi+2624], ymm8
	vmovdqa ymm4, ymm12
	vpbroadcastq ymm10, QWORD PTR [rdi+4280]
	vpbroadcastq ymm9, QWORD PTR [rdi+4536]
	vpermq ymm8, ymm5, 0
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm11, ymm8, ymm10
	vmovdqu ymm15, YMMWORD PTR [rdi+3168]
	vpermq ymm12, ymm15, 193
	vmovdqu ymm15, YMMWORD PTR [rdi+2912]
	vpblendd ymm12, ymm12, ymm15, 60
	vpbroadcastq ymm13, QWORD PTR [rdi+2664]
	vpblendd ymm13, ymm9, ymm13, 3
	vpblendd ymm13, ymm13, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1152], ymm13
	vpermq ymm14, ymm5, 85
	vpblendd ymm14, ymm14, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2912], ymm14
	vpermq ymm8, ymm5, 56
	vmovdqu ymm15, YMMWORD PTR [rdi+2656]
	vpblendd ymm8, ymm8, ymm15, 195
	vmovdqu YMMWORD PTR [rdi+2656], ymm8
	vmovdqa ymm5, ymm12
	vpbroadcastq ymm10, QWORD PTR [rdi+4312]
	vpbroadcastq ymm9, QWORD PTR [rdi+4568]
	vpermq ymm8, ymm6, 0
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm11, ymm8, ymm10
	vmovdqu ymm15, YMMWORD PTR [rdi+3200]
	vpermq ymm12, ymm15, 193
	vmovdqu ymm15, YMMWORD PTR [rdi+2944]
	vpblendd ymm12, ymm12, ymm15, 60
	vpbroadcastq ymm13, QWORD PTR [rdi+2696]
	vpblendd ymm13, ymm9, ymm13, 3
	vpblendd ymm13, ymm13, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1184], ymm13
	vpermq ymm14, ymm6, 85
	vpblendd ymm14, ymm14, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2944], ymm14
	vpermq ymm8, ymm6, 56
	vmovdqu ymm15, YMMWORD PTR [rdi+2688]
	vpblendd ymm8, ymm8, ymm15, 195
	vmovdqu YMMWORD PTR [rdi+2688], ymm8
	vmovdqa ymm6, ymm12
	vpbroadcastq ymm10, QWORD PTR [rdi+4344]
	vpbroadcastq ymm9, QWORD PTR [rdi+4600]
	vpermq ymm8, ymm7, 0
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm10, ymm10, ymm8
	vpsubq ymm11, ymm8, ymm10
	vmovdqu ymm15, YMMWORD PTR [rdi+3232]
	vpermq ymm12, ymm15, 193
	vmovdqu ymm15, YMMWORD PTR [rdi+2976]
	vpblendd ymm12, ymm12, ymm15, 60
	vpbroadcastq ymm13, QWORD PTR [rdi+2728]
	vpblendd ymm13, ymm9, ymm13, 3
	vpblendd ymm13, ymm13, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1216], ymm13
	vpermq ymm14, ymm7, 85
	vpblendd ymm14, ymm14, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2976], ymm14
	vpermq ymm8, ymm7, 56
	vmovdqu ymm15, YMMWORD PTR [rdi+2720]
	vpblendd ymm8, ymm8, ymm15, 195
	vmovdqu YMMWORD PTR [rdi+2720], ymm8
	vmovdqa ymm7, ymm12
	call {vg_p384_mul4n_avx2}
	vmovdqu ymm8, YMMWORD PTR [rdi+2496]
	vpermq ymm9, ymm0, 0
	vpsubq ymm9, ymm9, ymm8
	vpblendd ymm8, ymm8, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+2496], ymm8
	vpermq ymm10, ymm0, 255
	vpsubq ymm10, ymm10, ymm0
	vpblendd ymm10, ymm0, ymm10, 48
	vmovdqu ymm15, YMMWORD PTR [rdi+2752]
	vpblendd ymm10, ymm10, ymm15, 195
	vmovdqu YMMWORD PTR [rdi+2752], ymm10
	vmovdqu ymm8, YMMWORD PTR [rdi+2528]
	vpermq ymm9, ymm1, 0
	vpsubq ymm9, ymm9, ymm8
	vpblendd ymm8, ymm8, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+2528], ymm8
	vpermq ymm10, ymm1, 255
	vpsubq ymm10, ymm10, ymm1
	vpblendd ymm10, ymm1, ymm10, 48
	vmovdqu ymm15, YMMWORD PTR [rdi+2784]
	vpblendd ymm10, ymm10, ymm15, 195
	vmovdqu YMMWORD PTR [rdi+2784], ymm10
	vmovdqu ymm8, YMMWORD PTR [rdi+2560]
	vpermq ymm9, ymm2, 0
	vpsubq ymm9, ymm9, ymm8
	vpblendd ymm8, ymm8, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+2560], ymm8
	vpermq ymm10, ymm2, 255
	vpsubq ymm10, ymm10, ymm2
	vpblendd ymm10, ymm2, ymm10, 48
	vmovdqu ymm15, YMMWORD PTR [rdi+2816]
	vpblendd ymm10, ymm10, ymm15, 195
	vmovdqu YMMWORD PTR [rdi+2816], ymm10
	vmovdqu ymm8, YMMWORD PTR [rdi+2592]
	vpermq ymm9, ymm3, 0
	vpsubq ymm9, ymm9, ymm8
	vpblendd ymm8, ymm8, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+2592], ymm8
	vpermq ymm10, ymm3, 255
	vpsubq ymm10, ymm10, ymm3
	vpblendd ymm10, ymm3, ymm10, 48
	vmovdqu ymm15, YMMWORD PTR [rdi+2848]
	vpblendd ymm10, ymm10, ymm15, 195
	vmovdqu YMMWORD PTR [rdi+2848], ymm10
	vmovdqu ymm8, YMMWORD PTR [rdi+2624]
	vpermq ymm9, ymm4, 0
	vpsubq ymm9, ymm9, ymm8
	vpblendd ymm8, ymm8, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+2624], ymm8
	vpermq ymm10, ymm4, 255
	vpsubq ymm10, ymm10, ymm4
	vpblendd ymm10, ymm4, ymm10, 48
	vmovdqu ymm15, YMMWORD PTR [rdi+2880]
	vpblendd ymm10, ymm10, ymm15, 195
	vmovdqu YMMWORD PTR [rdi+2880], ymm10
	vmovdqu ymm8, YMMWORD PTR [rdi+2656]
	vpermq ymm9, ymm5, 0
	vpsubq ymm9, ymm9, ymm8
	vpblendd ymm8, ymm8, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+2656], ymm8
	vpermq ymm10, ymm5, 255
	vpsubq ymm10, ymm10, ymm5
	vpblendd ymm10, ymm5, ymm10, 48
	vmovdqu ymm15, YMMWORD PTR [rdi+2912]
	vpblendd ymm10, ymm10, ymm15, 195
	vmovdqu YMMWORD PTR [rdi+2912], ymm10
	vmovdqu ymm8, YMMWORD PTR [rdi+2688]
	vpermq ymm9, ymm6, 0
	vpsubq ymm9, ymm9, ymm8
	vpblendd ymm8, ymm8, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+2688], ymm8
	vpermq ymm10, ymm6, 255
	vpsubq ymm10, ymm10, ymm6
	vpblendd ymm10, ymm6, ymm10, 48
	vmovdqu ymm15, YMMWORD PTR [rdi+2944]
	vpblendd ymm10, ymm10, ymm15, 195
	vmovdqu YMMWORD PTR [rdi+2944], ymm10
	vmovdqu ymm8, YMMWORD PTR [rdi+2720]
	vpermq ymm9, ymm7, 0
	vpsubq ymm9, ymm9, ymm8
	vpblendd ymm8, ymm8, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+2720], ymm8
	vpermq ymm10, ymm7, 255
	vpsubq ymm10, ymm10, ymm7
	vpblendd ymm10, ymm7, ymm10, 48
	vmovdqu ymm15, YMMWORD PTR [rdi+2976]
	vpblendd ymm10, ymm10, ymm15, 195
	vmovdqu YMMWORD PTR [rdi+2976], ymm10
	sub rbx, 1
	ret
	.p2align 6
