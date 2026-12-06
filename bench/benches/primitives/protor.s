.p2align 6
.global protor_calib
.global _protor_calib
protor_calib:
_protor_calib:
	sub sp, sp, #256
	stp q8, q9, [sp, #0]
	stp q10, q11, [sp, #32]
	stp q12, q13, [sp, #64]
	stp q14, q15, [sp, #96]
	stp x19, x20, [sp, #128]
	stp x21, x22, [sp, #144]
	stp x23, x24, [sp, #160]
	stp x25, x26, [sp, #176]
	stp x27, x28, [sp, #192]
	stp x29, x30, [sp, #208]
	str x1, [sp, #224]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 6
1:
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	add x1, x1, x2
	ldr x16, [sp, #224]
	subs x16, x16, #1
	str x16, [sp, #224]
	b.ne 1b
	ldp q8, q9, [sp, #0]
	ldp q10, q11, [sp, #32]
	ldp q12, q13, [sp, #64]
	ldp q14, q15, [sp, #96]
	ldp x19, x20, [sp, #128]
	ldp x21, x22, [sp, #144]
	ldp x23, x24, [sp, #160]
	ldp x25, x26, [sp, #176]
	ldp x27, x28, [sp, #192]
	ldp x29, x30, [sp, #208]
	add sp, sp, #256
	ret
.p2align 6
.global protor_dbl_cur
.global _protor_dbl_cur
protor_dbl_cur:
_protor_dbl_cur:
	sub sp, sp, #256
	stp q8, q9, [sp, #0]
	stp q10, q11, [sp, #32]
	stp q12, q13, [sp, #64]
	stp q14, q15, [sp, #96]
	stp x19, x20, [sp, #128]
	stp x21, x22, [sp, #144]
	stp x23, x24, [sp, #160]
	stp x25, x26, [sp, #176]
	stp x27, x28, [sp, #192]
	stp x29, x30, [sp, #208]
	str x1, [sp, #224]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 6
1:
	mov v31.d[0], x30
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	add x10, x1, x1
	add x11, x2, x2
	add x12, x3, x3
	add x13, x4, x4
	add x14, x5, x5
	add x15, x6, x6
	add x19, x7, x7
	add x20, x8, x8
	add x21, x9, x9
	mul x22, x11, x21
	umulh x23, x11, x21
	mul x24, x12, x20
	umulh x17, x12, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x19
	umulh x17, x13, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x15
	umulh x17, x14, x15
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x1, x1
	umulh x17, x1, x1
	adds x22, x22, x24
	adc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	mul x22, x10, x2
	umulh x23, x10, x2
	mul x24, x12, x21
	umulh x17, x12, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x20
	umulh x17, x13, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x19
	umulh x17, x14, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x6
	umulh x17, x15, x6
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	mul x22, x10, x3
	umulh x23, x10, x3
	mul x24, x13, x21
	umulh x17, x13, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x20
	umulh x17, x14, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x19
	umulh x17, x15, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x2, x2
	umulh x17, x2, x2
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	mul x22, x10, x4
	umulh x23, x10, x4
	mul x24, x11, x3
	umulh x17, x11, x3
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x21
	umulh x17, x14, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x20
	umulh x17, x15, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x7
	umulh x17, x19, x7
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	mul x22, x10, x5
	umulh x23, x10, x5
	mul x24, x11, x4
	umulh x17, x11, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x21
	umulh x17, x15, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x20
	umulh x17, x19, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x3, x3
	umulh x17, x3, x3
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	mul x22, x10, x6
	umulh x23, x10, x6
	mul x24, x11, x5
	umulh x17, x11, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x4
	umulh x17, x12, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x21
	umulh x17, x19, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x8
	umulh x17, x20, x8
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	mul x22, x10, x7
	umulh x23, x10, x7
	mul x24, x11, x6
	umulh x17, x11, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x5
	umulh x17, x12, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x21
	umulh x17, x20, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x4, x4
	umulh x17, x4, x4
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	mul x22, x10, x8
	umulh x23, x10, x8
	mul x24, x11, x7
	umulh x17, x11, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x6
	umulh x17, x12, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x5
	umulh x17, x13, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x21, x9
	umulh x17, x21, x9
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	mul x22, x10, x9
	umulh x23, x10, x9
	mul x24, x11, x8
	umulh x17, x11, x8
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x7
	umulh x17, x12, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x6
	umulh x17, x13, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x5, x5
	umulh x17, x5, x5
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #576
	add x10, x1, x1
	add x11, x2, x2
	add x12, x3, x3
	add x13, x4, x4
	add x14, x5, x5
	add x15, x6, x6
	add x19, x7, x7
	add x20, x8, x8
	add x21, x9, x9
	mul x22, x11, x21
	umulh x23, x11, x21
	mul x24, x12, x20
	umulh x17, x12, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x19
	umulh x17, x13, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x15
	umulh x17, x14, x15
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x1, x1
	umulh x17, x1, x1
	adds x22, x22, x24
	adc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	mul x22, x10, x2
	umulh x23, x10, x2
	mul x24, x12, x21
	umulh x17, x12, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x20
	umulh x17, x13, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x19
	umulh x17, x14, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x6
	umulh x17, x15, x6
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	mul x22, x10, x3
	umulh x23, x10, x3
	mul x24, x13, x21
	umulh x17, x13, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x20
	umulh x17, x14, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x19
	umulh x17, x15, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x2, x2
	umulh x17, x2, x2
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	mul x22, x10, x4
	umulh x23, x10, x4
	mul x24, x11, x3
	umulh x17, x11, x3
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x21
	umulh x17, x14, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x20
	umulh x17, x15, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x7
	umulh x17, x19, x7
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	mul x22, x10, x5
	umulh x23, x10, x5
	mul x24, x11, x4
	umulh x17, x11, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x21
	umulh x17, x15, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x20
	umulh x17, x19, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x3, x3
	umulh x17, x3, x3
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	mul x22, x10, x6
	umulh x23, x10, x6
	mul x24, x11, x5
	umulh x17, x11, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x4
	umulh x17, x12, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x21
	umulh x17, x19, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x8
	umulh x17, x20, x8
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	mul x22, x10, x7
	umulh x23, x10, x7
	mul x24, x11, x6
	umulh x17, x11, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x5
	umulh x17, x12, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x21
	umulh x17, x20, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x4, x4
	umulh x17, x4, x4
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	mul x22, x10, x8
	umulh x23, x10, x8
	mul x24, x11, x7
	umulh x17, x11, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x6
	umulh x17, x12, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x5
	umulh x17, x13, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x21, x9
	umulh x17, x21, x9
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	mul x22, x10, x9
	umulh x23, x10, x9
	mul x24, x11, x8
	umulh x17, x11, x8
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x7
	umulh x17, x12, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x6
	umulh x17, x13, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x5, x5
	umulh x17, x5, x5
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	sub x16, x16, x10
	str x16, [x0, #864]
	sub x16, x23, x2
	sub x16, x16, x11
	str x16, [x0, #872]
	sub x16, x23, x3
	sub x16, x16, x12
	str x16, [x0, #880]
	sub x16, x23, x4
	sub x16, x16, x13
	str x16, [x0, #888]
	sub x16, x23, x5
	sub x16, x16, x14
	str x16, [x0, #896]
	sub x16, x23, x6
	sub x16, x16, x15
	str x16, [x0, #904]
	sub x16, x23, x7
	sub x16, x16, x19
	str x16, [x0, #912]
	sub x16, x23, x8
	sub x16, x16, x20
	str x16, [x0, #920]
	sub x16, x23, x9
	sub x16, x16, x21
	str x16, [x0, #928]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	ldr x16, [x0, #432]
	add x1, x1, x16
	ldr x16, [x0, #440]
	add x2, x2, x16
	ldr x16, [x0, #448]
	add x3, x3, x16
	ldr x16, [x0, #456]
	add x4, x4, x16
	ldr x16, [x0, #464]
	add x5, x5, x16
	ldr x16, [x0, #472]
	add x6, x6, x16
	ldr x16, [x0, #480]
	add x7, x7, x16
	ldr x16, [x0, #488]
	add x8, x8, x16
	ldr x16, [x0, #496]
	add x9, x9, x16
	add x27, x0, #432
	add x10, x1, x1
	add x11, x2, x2
	add x12, x3, x3
	add x13, x4, x4
	add x14, x5, x5
	add x15, x6, x6
	add x19, x7, x7
	add x20, x8, x8
	add x21, x9, x9
	mul x22, x11, x21
	umulh x23, x11, x21
	mul x24, x12, x20
	umulh x17, x12, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x19
	umulh x17, x13, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x15
	umulh x17, x14, x15
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x1, x1
	umulh x17, x1, x1
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #864]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	mul x22, x10, x2
	umulh x23, x10, x2
	mul x24, x12, x21
	umulh x17, x12, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x20
	umulh x17, x13, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x19
	umulh x17, x14, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x6
	umulh x17, x15, x6
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #872]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	mul x22, x10, x3
	umulh x23, x10, x3
	mul x24, x13, x21
	umulh x17, x13, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x20
	umulh x17, x14, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x19
	umulh x17, x15, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x2, x2
	umulh x17, x2, x2
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #880]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	mul x22, x10, x4
	umulh x23, x10, x4
	mul x24, x11, x3
	umulh x17, x11, x3
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x21
	umulh x17, x14, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x20
	umulh x17, x15, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x7
	umulh x17, x19, x7
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #888]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	mul x22, x10, x5
	umulh x23, x10, x5
	mul x24, x11, x4
	umulh x17, x11, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x21
	umulh x17, x15, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x20
	umulh x17, x19, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x3, x3
	umulh x17, x3, x3
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #896]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	mul x22, x10, x6
	umulh x23, x10, x6
	mul x24, x11, x5
	umulh x17, x11, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x4
	umulh x17, x12, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x21
	umulh x17, x19, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x8
	umulh x17, x20, x8
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #904]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	mul x22, x10, x7
	umulh x23, x10, x7
	mul x24, x11, x6
	umulh x17, x11, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x5
	umulh x17, x12, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x21
	umulh x17, x20, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x4, x4
	umulh x17, x4, x4
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #912]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	mul x22, x10, x8
	umulh x23, x10, x8
	mul x24, x11, x7
	umulh x17, x11, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x6
	umulh x17, x12, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x5
	umulh x17, x13, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x21, x9
	umulh x17, x21, x9
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #920]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	mul x22, x10, x9
	umulh x23, x10, x9
	mul x24, x11, x8
	umulh x17, x11, x8
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x7
	umulh x17, x12, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x6
	umulh x17, x13, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x5, x5
	umulh x17, x5, x5
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #928]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	ldr x16, [x0, #504]
	add x10, x10, x16
	ldr x16, [x0, #512]
	add x11, x11, x16
	ldr x16, [x0, #520]
	add x12, x12, x16
	ldr x16, [x0, #528]
	add x13, x13, x16
	ldr x16, [x0, #536]
	add x14, x14, x16
	ldr x16, [x0, #544]
	add x15, x15, x16
	ldr x16, [x0, #552]
	add x19, x19, x16
	ldr x16, [x0, #560]
	add x20, x20, x16
	ldr x16, [x0, #568]
	add x21, x21, x16
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #504]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #512]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #520]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #528]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #536]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #544]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #552]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #560]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #568]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #648
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #576
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	lsl x10, x10, #2
	lsl x11, x11, #2
	lsl x12, x12, #2
	lsl x13, x13, #2
	lsl x14, x14, #2
	lsl x15, x15, #2
	lsl x19, x19, #2
	lsl x20, x20, #2
	lsl x21, x21, #2
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #720
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	add x27, x0, #792
	add x10, x1, x1
	add x11, x2, x2
	add x12, x3, x3
	add x13, x4, x4
	add x14, x5, x5
	add x15, x6, x6
	add x19, x7, x7
	add x20, x8, x8
	add x21, x9, x9
	mul x22, x11, x21
	umulh x23, x11, x21
	mul x24, x12, x20
	umulh x17, x12, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x19
	umulh x17, x13, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x15
	umulh x17, x14, x15
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x1, x1
	umulh x17, x1, x1
	adds x22, x22, x24
	adc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	mul x22, x10, x2
	umulh x23, x10, x2
	mul x24, x12, x21
	umulh x17, x12, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x20
	umulh x17, x13, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x19
	umulh x17, x14, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x6
	umulh x17, x15, x6
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	mul x22, x10, x3
	umulh x23, x10, x3
	mul x24, x13, x21
	umulh x17, x13, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x20
	umulh x17, x14, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x19
	umulh x17, x15, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x2, x2
	umulh x17, x2, x2
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	mul x22, x10, x4
	umulh x23, x10, x4
	mul x24, x11, x3
	umulh x17, x11, x3
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x21
	umulh x17, x14, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x20
	umulh x17, x15, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x7
	umulh x17, x19, x7
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	mul x22, x10, x5
	umulh x23, x10, x5
	mul x24, x11, x4
	umulh x17, x11, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x21
	umulh x17, x15, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x20
	umulh x17, x19, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x3, x3
	umulh x17, x3, x3
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	mul x22, x10, x6
	umulh x23, x10, x6
	mul x24, x11, x5
	umulh x17, x11, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x4
	umulh x17, x12, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x21
	umulh x17, x19, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x8
	umulh x17, x20, x8
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	mul x22, x10, x7
	umulh x23, x10, x7
	mul x24, x11, x6
	umulh x17, x11, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x5
	umulh x17, x12, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x21
	umulh x17, x20, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x4, x4
	umulh x17, x4, x4
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	mul x22, x10, x8
	umulh x23, x10, x8
	mul x24, x11, x7
	umulh x17, x11, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x6
	umulh x17, x12, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x5
	umulh x17, x13, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x21, x9
	umulh x17, x21, x9
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	mul x22, x10, x9
	umulh x23, x10, x9
	mul x24, x11, x8
	umulh x17, x11, x8
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x7
	umulh x17, x12, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x6
	umulh x17, x13, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x5, x5
	umulh x17, x5, x5
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #648
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #1
	add x1, x1, x16
	lsl x16, x2, #1
	add x2, x2, x16
	lsl x16, x3, #1
	add x3, x3, x16
	lsl x16, x4, #1
	add x4, x4, x16
	lsl x16, x5, #1
	add x5, x5, x16
	lsl x16, x6, #1
	add x6, x6, x16
	lsl x16, x7, #1
	add x7, x7, x16
	lsl x16, x8, #1
	add x8, x8, x16
	lsl x16, x9, #1
	add x9, x9, x16
	add x27, x0, #288
	add x10, x1, x1
	add x11, x2, x2
	add x12, x3, x3
	add x13, x4, x4
	add x14, x5, x5
	add x15, x6, x6
	add x19, x7, x7
	add x20, x8, x8
	add x21, x9, x9
	mul x22, x11, x21
	umulh x23, x11, x21
	mul x24, x12, x20
	umulh x17, x12, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x19
	umulh x17, x13, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x15
	umulh x17, x14, x15
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x1, x1
	umulh x17, x1, x1
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #864]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	mul x22, x10, x2
	umulh x23, x10, x2
	mul x24, x12, x21
	umulh x17, x12, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x20
	umulh x17, x13, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x19
	umulh x17, x14, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x6
	umulh x17, x15, x6
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #872]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	mul x22, x10, x3
	umulh x23, x10, x3
	mul x24, x13, x21
	umulh x17, x13, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x20
	umulh x17, x14, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x19
	umulh x17, x15, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x2, x2
	umulh x17, x2, x2
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #880]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	mul x22, x10, x4
	umulh x23, x10, x4
	mul x24, x11, x3
	umulh x17, x11, x3
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x21
	umulh x17, x14, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x20
	umulh x17, x15, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x7
	umulh x17, x19, x7
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #888]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	mul x22, x10, x5
	umulh x23, x10, x5
	mul x24, x11, x4
	umulh x17, x11, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x21
	umulh x17, x15, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x20
	umulh x17, x19, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x3, x3
	umulh x17, x3, x3
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #896]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	mul x22, x10, x6
	umulh x23, x10, x6
	mul x24, x11, x5
	umulh x17, x11, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x4
	umulh x17, x12, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x21
	umulh x17, x19, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x8
	umulh x17, x20, x8
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #904]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	mul x22, x10, x7
	umulh x23, x10, x7
	mul x24, x11, x6
	umulh x17, x11, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x5
	umulh x17, x12, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x21
	umulh x17, x20, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x4, x4
	umulh x17, x4, x4
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #912]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	mul x22, x10, x8
	umulh x23, x10, x8
	mul x24, x11, x7
	umulh x17, x11, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x6
	umulh x17, x12, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x5
	umulh x17, x13, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x21, x9
	umulh x17, x21, x9
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #920]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	mul x22, x10, x9
	umulh x23, x10, x9
	mul x24, x11, x8
	umulh x17, x11, x8
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x7
	umulh x17, x12, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x6
	umulh x17, x13, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x5, x5
	umulh x17, x5, x5
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #928]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #792
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #720
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #296]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #304]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #312]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #320]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #328]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #336]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #344]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #352]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #648
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #1
	add x1, x1, x16
	lsl x16, x2, #1
	add x2, x2, x16
	lsl x16, x3, #1
	add x3, x3, x16
	lsl x16, x4, #1
	add x4, x4, x16
	lsl x16, x5, #1
	add x5, x5, x16
	lsl x16, x6, #1
	add x6, x6, x16
	lsl x16, x7, #1
	add x7, x7, x16
	lsl x16, x8, #1
	add x8, x8, x16
	lsl x16, x9, #1
	add x9, x9, x16
	add x27, x0, #360
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #864]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #872]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #880]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #888]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #896]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #904]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #912]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #920]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #928]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	umov x30, v31.d[0]
	ldr x16, [sp, #224]
	subs x16, x16, #1
	str x16, [sp, #224]
	b.ne 1b
	ldp q8, q9, [sp, #0]
	ldp q10, q11, [sp, #32]
	ldp q12, q13, [sp, #64]
	ldp q14, q15, [sp, #96]
	ldp x19, x20, [sp, #128]
	ldp x21, x22, [sp, #144]
	ldp x23, x24, [sp, #160]
	ldp x25, x26, [sp, #176]
	ldp x27, x28, [sp, #192]
	ldp x29, x30, [sp, #208]
	add sp, sp, #256
	ret
.p2align 6
.global protor_dbl_neon
.global _protor_dbl_neon
protor_dbl_neon:
_protor_dbl_neon:
	sub sp, sp, #256
	stp q8, q9, [sp, #0]
	stp q10, q11, [sp, #32]
	stp q12, q13, [sp, #64]
	stp q14, q15, [sp, #96]
	stp x19, x20, [sp, #128]
	stp x21, x22, [sp, #144]
	stp x23, x24, [sp, #160]
	stp x25, x26, [sp, #176]
	stp x27, x28, [sp, #192]
	stp x29, x30, [sp, #208]
	str x1, [sp, #224]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 6
1:
	mov v31.d[0], x30
	str q8, [x0, #4688]
	str q9, [x0, #4704]
	str q10, [x0, #4720]
	str q11, [x0, #4736]
	str q12, [x0, #4752]
	str q13, [x0, #4768]
	str q14, [x0, #4784]
	str q15, [x0, #4800]
	str q30, [x0, #4816]
	str q31, [x0, #4832]
	movi v30.2d, #0
	not v30.16b, v30.16b
	ushr v30.2d, v30.2d, #6
	ushr v31.2d, v30.2d, #29
	shl v29.2d, v30.2d, #2
	movz x16, #4, lsl #0
	movi v28.2d, #0
	mov v28.d[0], x16
	sub v28.2d, v29.2d, v28.2d
	str q28, [x0, #4672]
	ldr q9, [x0, #432]
	ldr q10, [x0, #352]
	ldr q11, [x0, #368]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v0.2d, v9.2d, v10.2d
	trn2 v1.2d, v9.2d, v10.2d
	ldr q9, [x0, #448]
	ldr q10, [x0, #368]
	ldr q11, [x0, #384]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v2.2d, v9.2d, v10.2d
	trn2 v3.2d, v9.2d, v10.2d
	ldr q9, [x0, #464]
	ldr q10, [x0, #384]
	ldr q11, [x0, #400]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v4.2d, v9.2d, v10.2d
	trn2 v5.2d, v9.2d, v10.2d
	ldr q9, [x0, #480]
	ldr q10, [x0, #400]
	ldr q11, [x0, #416]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v6.2d, v9.2d, v10.2d
	trn2 v7.2d, v9.2d, v10.2d
	ldr q9, [x0, #496]
	ldr q10, [x0, #416]
	ldr q11, [x0, #432]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v8.2d, v9.2d, v10.2d
	ushr v18.2d, v8.2d, #58
	shl v18.2d, v18.2d, #1
	and v8.16b, v8.16b, v30.16b
	usra v8.2d, v7.2d, #58
	and v7.16b, v7.16b, v30.16b
	usra v7.2d, v6.2d, #58
	and v6.16b, v6.16b, v30.16b
	usra v6.2d, v5.2d, #58
	and v5.16b, v5.16b, v30.16b
	usra v5.2d, v4.2d, #58
	and v4.16b, v4.16b, v30.16b
	usra v4.2d, v3.2d, #58
	and v3.16b, v3.16b, v30.16b
	usra v3.2d, v2.2d, #58
	and v2.16b, v2.16b, v30.16b
	usra v2.2d, v1.2d, #58
	and v1.16b, v1.16b, v30.16b
	usra v1.2d, v0.2d, #58
	and v0.16b, v0.16b, v30.16b
	add v0.2d, v0.2d, v18.2d
	ushr v9.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	uzp1 v0.4s, v0.4s, v9.4s
	ushr v10.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	uzp1 v1.4s, v1.4s, v10.4s
	ushr v11.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	uzp1 v2.4s, v2.4s, v11.4s
	ushr v12.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	uzp1 v3.4s, v3.4s, v12.4s
	ushr v13.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	uzp1 v4.4s, v4.4s, v13.4s
	ushr v14.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	uzp1 v5.4s, v5.4s, v14.4s
	ushr v15.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	uzp1 v6.4s, v6.4s, v15.4s
	ushr v16.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	uzp1 v7.4s, v7.4s, v16.4s
	ushr v17.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	uzp1 v8.4s, v8.4s, v17.4s
	add x27, x0, #432
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	mul x25, x1, x10
	shl v27.4s, v0.4s, #1
	umulh x26, x1, x10
	str q27, [x0, #4240]
	stp x25, x26, [x0, #0]
	shl v28.4s, v0.4s, #2
	mul x16, x2, x11
	str q28, [x0, #4384]
	umulh x17, x2, x11
	shl v27.4s, v1.4s, #1
	stp x16, x17, [x0, #16]
	str q27, [x0, #4256]
	adds x25, x25, x16
	shl v28.4s, v1.4s, #2
	adc x26, x26, x17
	str q28, [x0, #4400]
	mul x16, x3, x12
	umulh x17, x3, x12
	shl v27.4s, v2.4s, #1
	stp x16, x17, [x0, #32]
	str q27, [x0, #4272]
	adds x25, x25, x16
	shl v28.4s, v2.4s, #2
	adc x26, x26, x17
	str q28, [x0, #4416]
	mul x16, x4, x13
	shl v27.4s, v3.4s, #1
	umulh x17, x4, x13
	str q27, [x0, #4288]
	stp x16, x17, [x0, #48]
	shl v28.4s, v3.4s, #2
	adds x25, x25, x16
	str q28, [x0, #4432]
	adc x26, x26, x17
	mul x16, x5, x14
	shl v27.4s, v4.4s, #1
	umulh x17, x5, x14
	str q27, [x0, #4304]
	stp x16, x17, [x0, #64]
	shl v28.4s, v4.4s, #2
	adds x25, x25, x16
	str q28, [x0, #4448]
	adc x26, x26, x17
	shl v27.4s, v5.4s, #1
	mul x16, x6, x15
	str q27, [x0, #4320]
	umulh x17, x6, x15
	shl v28.4s, v5.4s, #2
	stp x16, x17, [x0, #80]
	str q28, [x0, #4464]
	adds x25, x25, x16
	adc x26, x26, x17
	shl v27.4s, v6.4s, #1
	mul x16, x7, x19
	str q27, [x0, #4336]
	umulh x17, x7, x19
	shl v28.4s, v6.4s, #2
	stp x16, x17, [x0, #96]
	str q28, [x0, #4480]
	adds x25, x25, x16
	shl v27.4s, v7.4s, #1
	adc x26, x26, x17
	str q27, [x0, #4352]
	mul x16, x8, x20
	shl v28.4s, v7.4s, #2
	umulh x17, x8, x20
	str q28, [x0, #4496]
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	shl v27.4s, v8.4s, #1
	adc x26, x26, x17
	str q27, [x0, #4368]
	mul x16, x9, x21
	shl v28.4s, v8.4s, #2
	umulh x17, x9, x21
	str q28, [x0, #4512]
	stp x16, x17, [x0, #128]
	ext v9.16b, v8.16b, v0.16b, #8
	adds x25, x25, x16
	ext v10.16b, v0.16b, v1.16b, #8
	adc x26, x26, x17
	ext v11.16b, v1.16b, v2.16b, #8
	adds x25, x25, x25
	ext v12.16b, v2.16b, v3.16b, #8
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	ext v13.16b, v3.16b, v4.16b, #8
	subs x25, x25, x16
	ext v14.16b, v4.16b, v5.16b, #8
	sbc x26, x26, x17
	ext v15.16b, v5.16b, v6.16b, #8
	stp x25, x26, [x0, #144]
	ext v16.16b, v6.16b, v7.16b, #8
	ldp x16, x17, [x0, #16]
	ext v17.16b, v7.16b, v8.16b, #8
	subs x25, x25, x16
	umull v18.2d, v0.2s, v0.2s
	sbc x26, x26, x17
	umull2 v20.2d, v0.4s, v0.4s
	stp x25, x26, [x0, #160]
	ldr q27, [x0, #4240]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	umull v19.2d, v27.2s, v10.2s
	sbc x26, x26, x17
	umlal v20.2d, v27.2s, v1.2s
	stp x25, x26, [x0, #176]
	umull v21.2d, v27.2s, v11.2s
	ldp x16, x17, [x0, #48]
	umull v22.2d, v27.2s, v2.2s
	subs x25, x25, x16
	umull v23.2d, v27.2s, v12.2s
	sbc x26, x26, x17
	umull v24.2d, v27.2s, v3.2s
	stp x25, x26, [x0, #192]
	umull v25.2d, v27.2s, v13.2s
	ldp x16, x17, [x0, #64]
	umull v26.2d, v27.2s, v4.2s
	subs x25, x25, x16
	sbc x26, x26, x17
	umlal2 v21.2d, v27.4s, v10.4s
	stp x25, x26, [x0, #208]
	umlal2 v22.2d, v27.4s, v1.4s
	ldp x16, x17, [x0, #80]
	umlal2 v23.2d, v27.4s, v11.4s
	subs x25, x25, x16
	umlal2 v24.2d, v27.4s, v2.4s
	sbc x26, x26, x17
	umlal2 v25.2d, v27.4s, v12.4s
	stp x25, x26, [x0, #224]
	umlal2 v26.2d, v27.4s, v3.4s
	ldp x16, x17, [x0, #96]
	ldr q27, [x0, #4384]
	subs x25, x25, x16
	umlal2 v18.2d, v27.4s, v8.4s
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	umlal v22.2d, v1.2s, v1.2s
	ldp x16, x17, [x0, #112]
	umlal2 v24.2d, v1.4s, v1.4s
	subs x25, x25, x16
	ldr q27, [x0, #4256]
	sbc x26, x26, x17
	umlal v23.2d, v27.2s, v11.2s
	stp x25, x26, [x0, #256]
	umlal v24.2d, v27.2s, v2.2s
	ldp x16, x17, [x0, #128]
	umlal v25.2d, v27.2s, v12.2s
	subs x25, x25, x16
	umlal v26.2d, v27.2s, v3.2s
	sbc x26, x26, x17
	umlal2 v25.2d, v27.4s, v11.4s
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	umlal2 v26.2d, v27.4s, v2.4s
	add x16, x2, x9
	ldr q27, [x0, #4400]
	add x17, x11, x21
	umlal v18.2d, v27.2s, v8.2s
	mul x24, x16, x17
	umlal v19.2d, v27.2s, v9.2s
	umulh x17, x16, x17
	umlal2 v18.2d, v27.4s, v7.4s
	adds x22, x22, x24
	umlal2 v19.2d, v27.4s, v17.4s
	adc x23, x23, x17
	umlal2 v20.2d, v27.4s, v8.4s
	add x16, x3, x8
	add x17, x12, x20
	umlal v26.2d, v2.2s, v2.2s
	mul x24, x16, x17
	ldr q27, [x0, #4416]
	umulh x17, x16, x17
	umlal v18.2d, v27.2s, v7.2s
	adds x22, x22, x24
	umlal v19.2d, v27.2s, v17.2s
	adc x23, x23, x17
	umlal v20.2d, v27.2s, v8.2s
	add x16, x4, x7
	umlal v21.2d, v27.2s, v9.2s
	add x17, x13, x19
	umlal2 v18.2d, v27.4s, v6.4s
	mul x24, x16, x17
	umlal2 v19.2d, v27.4s, v16.4s
	umulh x17, x16, x17
	adds x22, x22, x24
	umlal2 v20.2d, v27.4s, v7.4s
	adc x23, x23, x17
	umlal2 v21.2d, v27.4s, v17.4s
	add x16, x5, x6
	umlal2 v22.2d, v27.4s, v8.4s
	add x17, x14, x15
	ldr q27, [x0, #4432]
	mul x24, x16, x17
	umlal v18.2d, v27.2s, v6.2s
	umulh x17, x16, x17
	umlal v19.2d, v27.2s, v16.2s
	adds x22, x22, x24
	umlal v20.2d, v27.2s, v7.2s
	adc x23, x23, x17
	umlal v21.2d, v27.2s, v17.2s
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	umlal v22.2d, v27.2s, v8.2s
	ldp x16, x17, [x0, #144]
	umlal v23.2d, v27.2s, v9.2s
	subs x22, x22, x16
	umlal2 v18.2d, v27.4s, v5.4s
	sbc x23, x23, x17
	umlal2 v19.2d, v27.4s, v15.4s
	and x16, x22, x28
	umlal2 v20.2d, v27.4s, v6.4s
	extr x25, x23, x22, #58
	umlal2 v21.2d, v27.4s, v16.4s
	str x16, [x0, #432]
	umlal2 v22.2d, v27.4s, v7.4s
	lsr x26, x23, #58
	umlal2 v23.2d, v27.4s, v17.4s
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	umlal2 v24.2d, v27.4s, v8.4s
	lsl x22, x22, #1
	ldr q27, [x0, #4304]
	add x16, x3, x9
	umlal2 v18.2d, v27.4s, v4.4s
	add x17, x12, x21
	ldr q27, [x0, #4448]
	mul x24, x16, x17
	umlal v18.2d, v27.2s, v5.2s
	umulh x17, x16, x17
	umlal v19.2d, v27.2s, v15.2s
	adds x22, x22, x24
	umlal v20.2d, v27.2s, v6.2s
	adc x23, x23, x17
	umlal v21.2d, v27.2s, v16.2s
	add x16, x4, x8
	add x17, x13, x20
	umlal v22.2d, v27.2s, v7.2s
	mul x24, x16, x17
	umlal v23.2d, v27.2s, v17.2s
	umulh x17, x16, x17
	umlal v24.2d, v27.2s, v8.2s
	adds x22, x22, x24
	umlal v25.2d, v27.2s, v9.2s
	adc x23, x23, x17
	umlal2 v19.2d, v27.4s, v14.4s
	add x16, x5, x7
	umlal2 v20.2d, v27.4s, v5.4s
	add x17, x14, x19
	umlal2 v21.2d, v27.4s, v15.4s
	mul x24, x16, x17
	umlal2 v22.2d, v27.4s, v6.4s
	umulh x17, x16, x17
	adds x22, x22, x24
	umlal2 v23.2d, v27.4s, v16.4s
	adc x23, x23, x17
	umlal2 v24.2d, v27.4s, v7.4s
	extr x23, x23, x22, #63
	umlal2 v25.2d, v27.4s, v17.4s
	lsl x22, x22, #1
	umlal2 v26.2d, v27.4s, v8.4s
	add x16, x1, x2
	ldr q27, [x0, #4320]
	add x17, x10, x11
	umlal v20.2d, v27.2s, v5.2s
	mul x24, x16, x17
	umlal2 v22.2d, v27.4s, v5.4s
	umulh x17, x16, x17
	ldr q27, [x0, #4464]
	adds x22, x22, x24
	adc x23, x23, x17
	umlal v21.2d, v27.2s, v15.2s
	ldp x16, x17, [x0, #160]
	umlal v22.2d, v27.2s, v6.2s
	subs x22, x22, x16
	umlal v23.2d, v27.2s, v16.2s
	sbc x23, x23, x17
	umlal v24.2d, v27.2s, v7.2s
	adds x22, x22, x25
	umlal v25.2d, v27.2s, v17.2s
	adc x23, x23, x26
	umlal v26.2d, v27.2s, v8.2s
	and x16, x22, x28
	umlal2 v23.2d, v27.4s, v15.4s
	extr x25, x23, x22, #58
	umlal2 v24.2d, v27.4s, v6.4s
	str x16, [x0, #440]
	lsr x26, x23, #58
	umlal2 v25.2d, v27.4s, v16.4s
	ldp x22, x23, [x0, #16]
	umlal2 v26.2d, v27.4s, v7.4s
	add x16, x4, x9
	ldr q27, [x0, #4336]
	add x17, x13, x21
	umlal v24.2d, v27.2s, v6.2s
	mul x24, x16, x17
	umlal2 v26.2d, v27.4s, v6.4s
	umulh x17, x16, x17
	ldr q27, [x0, #4480]
	adds x22, x22, x24
	umlal v25.2d, v27.2s, v16.2s
	adc x23, x23, x17
	umlal v26.2d, v27.2s, v7.2s
	add x16, x5, x8
	add x17, x14, x20
	str q18, [x0, #4528]
	mul x24, x16, x17
	str q19, [x0, #4544]
	umulh x17, x16, x17
	str q20, [x0, #4560]
	adds x22, x22, x24
	str q21, [x0, #4576]
	adc x23, x23, x17
	str q22, [x0, #4592]
	add x16, x6, x7
	str q23, [x0, #4608]
	add x17, x15, x19
	str q24, [x0, #4624]
	mul x24, x16, x17
	umulh x17, x16, x17
	str q25, [x0, #4640]
	adds x22, x22, x24
	str q26, [x0, #4656]
	adc x23, x23, x17
	ldr q27, [x0, #4240]
	extr x23, x23, x22, #63
	umull v18.2d, v27.2s, v14.2s
	lsl x22, x22, #1
	umull v19.2d, v27.2s, v5.2s
	add x16, x1, x3
	umull v20.2d, v27.2s, v15.2s
	add x17, x10, x12
	umull v21.2d, v27.2s, v6.2s
	mul x24, x16, x17
	umull v22.2d, v27.2s, v16.2s
	umulh x17, x16, x17
	adds x22, x22, x24
	umull v23.2d, v27.2s, v7.2s
	adc x23, x23, x17
	umull v24.2d, v27.2s, v17.2s
	ldp x16, x17, [x0, #176]
	umull v25.2d, v27.2s, v8.2s
	subs x22, x22, x16
	umull v26.2d, v27.2s, v9.2s
	sbc x23, x23, x17
	umlal2 v18.2d, v27.4s, v13.4s
	adds x22, x22, x25
	umlal2 v19.2d, v27.4s, v4.4s
	adc x23, x23, x26
	umlal2 v20.2d, v27.4s, v14.4s
	and x16, x22, x28
	umlal2 v21.2d, v27.4s, v5.4s
	extr x25, x23, x22, #58
	str x16, [x0, #448]
	umlal2 v22.2d, v27.4s, v15.4s
	lsr x26, x23, #58
	umlal2 v23.2d, v27.4s, v6.4s
	ldp x22, x23, [x0, #96]
	umlal2 v24.2d, v27.4s, v16.4s
	extr x23, x23, x22, #63
	umlal2 v25.2d, v27.4s, v7.4s
	lsl x22, x22, #1
	umlal2 v26.2d, v27.4s, v17.4s
	add x16, x5, x9
	ldr q27, [x0, #4256]
	add x17, x14, x21
	umlal v18.2d, v27.2s, v13.2s
	mul x24, x16, x17
	umlal v19.2d, v27.2s, v4.2s
	umulh x17, x16, x17
	adds x22, x22, x24
	umlal v20.2d, v27.2s, v14.2s
	adc x23, x23, x17
	umlal v21.2d, v27.2s, v5.2s
	add x16, x6, x8
	umlal v22.2d, v27.2s, v15.2s
	add x17, x15, x20
	umlal v23.2d, v27.2s, v6.2s
	mul x24, x16, x17
	umlal v24.2d, v27.2s, v16.2s
	umulh x17, x16, x17
	umlal v25.2d, v27.2s, v7.2s
	adds x22, x22, x24
	umlal v26.2d, v27.2s, v17.2s
	adc x23, x23, x17
	umlal2 v18.2d, v27.4s, v12.4s
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	umlal2 v19.2d, v27.4s, v3.4s
	add x16, x1, x4
	umlal2 v20.2d, v27.4s, v13.4s
	add x17, x10, x13
	umlal2 v21.2d, v27.4s, v4.4s
	mul x24, x16, x17
	umlal2 v22.2d, v27.4s, v14.4s
	umulh x17, x16, x17
	umlal2 v23.2d, v27.4s, v5.4s
	adds x22, x22, x24
	umlal2 v24.2d, v27.4s, v15.4s
	adc x23, x23, x17
	umlal2 v25.2d, v27.4s, v6.4s
	add x16, x2, x3
	umlal2 v26.2d, v27.4s, v16.4s
	add x17, x11, x12
	mul x24, x16, x17
	umlal2 v19.2d, v2.4s, v2.4s
	umulh x17, x16, x17
	ldr q27, [x0, #4272]
	adds x22, x22, x24
	umlal v18.2d, v27.2s, v12.2s
	adc x23, x23, x17
	umlal v19.2d, v27.2s, v3.2s
	ldp x16, x17, [x0, #192]
	umlal v20.2d, v27.2s, v13.2s
	subs x22, x22, x16
	umlal v21.2d, v27.2s, v4.2s
	sbc x23, x23, x17
	umlal v22.2d, v27.2s, v14.2s
	adds x22, x22, x25
	umlal v23.2d, v27.2s, v5.2s
	adc x23, x23, x26
	and x16, x22, x28
	umlal v24.2d, v27.2s, v15.2s
	extr x25, x23, x22, #58
	umlal v25.2d, v27.2s, v6.2s
	str x16, [x0, #456]
	umlal v26.2d, v27.2s, v16.2s
	lsr x26, x23, #58
	umlal2 v20.2d, v27.4s, v12.4s
	ldp x22, x23, [x0, #32]
	umlal2 v21.2d, v27.4s, v3.4s
	add x16, x6, x9
	umlal2 v22.2d, v27.4s, v13.4s
	add x17, x15, x21
	umlal2 v23.2d, v27.4s, v4.4s
	mul x24, x16, x17
	umlal2 v24.2d, v27.4s, v14.4s
	umulh x17, x16, x17
	adds x22, x22, x24
	umlal2 v25.2d, v27.4s, v5.4s
	adc x23, x23, x17
	umlal2 v26.2d, v27.4s, v15.4s
	add x16, x7, x8
	umlal v21.2d, v3.2s, v3.2s
	add x17, x19, x20
	umlal2 v23.2d, v3.4s, v3.4s
	mul x24, x16, x17
	ldr q27, [x0, #4288]
	umulh x17, x16, x17
	umlal v22.2d, v27.2s, v13.2s
	adds x22, x22, x24
	umlal v23.2d, v27.2s, v4.2s
	adc x23, x23, x17
	umlal v24.2d, v27.2s, v14.2s
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	umlal v25.2d, v27.2s, v5.2s
	add x16, x1, x5
	umlal v26.2d, v27.2s, v15.2s
	add x17, x10, x14
	umlal2 v24.2d, v27.4s, v13.4s
	mul x24, x16, x17
	umlal2 v25.2d, v27.4s, v4.4s
	umulh x17, x16, x17
	umlal2 v26.2d, v27.4s, v14.4s
	adds x22, x22, x24
	umlal v25.2d, v4.2s, v4.2s
	adc x23, x23, x17
	ldr q27, [x0, #4304]
	add x16, x2, x4
	umlal v26.2d, v27.2s, v14.2s
	add x17, x11, x13
	mul x24, x16, x17
	ldr q27, [x0, #4464]
	umulh x17, x16, x17
	umlal v18.2d, v27.2s, v9.2s
	adds x22, x22, x24
	umlal2 v18.2d, v27.4s, v17.4s
	adc x23, x23, x17
	umlal2 v19.2d, v27.4s, v8.4s
	ldp x16, x17, [x0, #208]
	ldr q27, [x0, #4480]
	subs x22, x22, x16
	umlal v18.2d, v27.2s, v17.2s
	sbc x23, x23, x17
	umlal v19.2d, v27.2s, v8.2s
	adds x22, x22, x25
	adc x23, x23, x26
	umlal v20.2d, v27.2s, v9.2s
	and x16, x22, x28
	umlal2 v18.2d, v27.4s, v16.4s
	extr x25, x23, x22, #58
	umlal2 v19.2d, v27.4s, v7.4s
	str x16, [x0, #464]
	umlal2 v20.2d, v27.4s, v17.4s
	lsr x26, x23, #58
	umlal2 v21.2d, v27.4s, v8.4s
	ldp x22, x23, [x0, #112]
	ldr q27, [x0, #4352]
	extr x23, x23, x22, #63
	umlal v19.2d, v27.2s, v7.2s
	lsl x22, x22, #1
	umlal2 v21.2d, v27.4s, v7.4s
	add x16, x7, x9
	add x17, x19, x21
	ldr q27, [x0, #4496]
	mul x24, x16, x17
	umlal v20.2d, v27.2s, v17.2s
	umulh x17, x16, x17
	umlal v21.2d, v27.2s, v8.2s
	adds x22, x22, x24
	umlal v22.2d, v27.2s, v9.2s
	adc x23, x23, x17
	umlal2 v22.2d, v27.4s, v17.4s
	extr x23, x23, x22, #63
	umlal2 v23.2d, v27.4s, v8.4s
	lsl x22, x22, #1
	ldr q27, [x0, #4368]
	add x16, x1, x6
	umlal v23.2d, v27.2s, v8.2s
	add x17, x10, x15
	mul x24, x16, x17
	umlal2 v25.2d, v27.4s, v8.4s
	umulh x17, x16, x17
	ldr q27, [x0, #4512]
	adds x22, x22, x24
	umlal v24.2d, v27.2s, v9.2s
	adc x23, x23, x17
	ldr q0, [x0, #4528]
	add x16, x2, x5
	ldr q1, [x0, #4544]
	add x17, x11, x14
	ldr q2, [x0, #4560]
	mul x24, x16, x17
	ldr q3, [x0, #4576]
	umulh x17, x16, x17
	ldr q4, [x0, #4592]
	adds x22, x22, x24
	adc x23, x23, x17
	ldr q5, [x0, #4608]
	add x16, x3, x4
	ldr q6, [x0, #4624]
	add x17, x12, x13
	ldr q7, [x0, #4640]
	mul x24, x16, x17
	ldr q8, [x0, #4656]
	umulh x17, x16, x17
	ushr v27.2d, v26.2d, #29
	adds x22, x22, x24
	shl v27.2d, v27.2d, #1
	adc x23, x23, x17
	and v26.16b, v26.16b, v31.16b
	ldp x16, x17, [x0, #224]
	usra v26.2d, v25.2d, #29
	subs x22, x22, x16
	sbc x23, x23, x17
	and v25.16b, v25.16b, v31.16b
	adds x22, x22, x25
	usra v25.2d, v24.2d, #29
	adc x23, x23, x26
	and v24.16b, v24.16b, v31.16b
	and x16, x22, x28
	usra v24.2d, v23.2d, #29
	extr x25, x23, x22, #58
	and v23.16b, v23.16b, v31.16b
	str x16, [x0, #472]
	usra v23.2d, v22.2d, #29
	lsr x26, x23, #58
	and v22.16b, v22.16b, v31.16b
	ldp x22, x23, [x0, #48]
	usra v22.2d, v21.2d, #29
	add x16, x8, x9
	add x17, x20, x21
	and v21.16b, v21.16b, v31.16b
	mul x24, x16, x17
	usra v21.2d, v20.2d, #29
	umulh x17, x16, x17
	and v20.16b, v20.16b, v31.16b
	adds x22, x22, x24
	usra v20.2d, v19.2d, #29
	adc x23, x23, x17
	and v19.16b, v19.16b, v31.16b
	extr x23, x23, x22, #63
	usra v19.2d, v18.2d, #29
	lsl x22, x22, #1
	and v18.16b, v18.16b, v31.16b
	add x16, x1, x7
	usra v18.2d, v8.2d, #29
	add x17, x10, x19
	mul x24, x16, x17
	and v8.16b, v8.16b, v31.16b
	umulh x17, x16, x17
	usra v8.2d, v7.2d, #29
	adds x22, x22, x24
	and v7.16b, v7.16b, v31.16b
	adc x23, x23, x17
	usra v7.2d, v6.2d, #29
	add x16, x2, x6
	and v6.16b, v6.16b, v31.16b
	add x17, x11, x15
	usra v6.2d, v5.2d, #29
	mul x24, x16, x17
	and v5.16b, v5.16b, v31.16b
	umulh x17, x16, x17
	usra v5.2d, v4.2d, #29
	adds x22, x22, x24
	adc x23, x23, x17
	and v4.16b, v4.16b, v31.16b
	add x16, x3, x5
	usra v4.2d, v3.2d, #29
	add x17, x12, x14
	and v3.16b, v3.16b, v31.16b
	mul x24, x16, x17
	usra v3.2d, v2.2d, #29
	umulh x17, x16, x17
	and v2.16b, v2.16b, v31.16b
	adds x22, x22, x24
	usra v2.2d, v1.2d, #29
	adc x23, x23, x17
	and v1.16b, v1.16b, v31.16b
	ldp x16, x17, [x0, #240]
	usra v1.2d, v0.2d, #29
	subs x22, x22, x16
	sbc x23, x23, x17
	and v0.16b, v0.16b, v31.16b
	adds x22, x22, x25
	add v0.2d, v0.2d, v27.2d
	adc x23, x23, x26
	ushr v27.2d, v26.2d, #29
	and x16, x22, x28
	shl v27.2d, v27.2d, #1
	extr x25, x23, x22, #58
	and v26.16b, v26.16b, v31.16b
	str x16, [x0, #480]
	usra v26.2d, v25.2d, #29
	lsr x26, x23, #58
	and v25.16b, v25.16b, v31.16b
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	usra v25.2d, v24.2d, #29
	lsl x22, x22, #1
	and v24.16b, v24.16b, v31.16b
	extr x23, x23, x22, #63
	usra v24.2d, v23.2d, #29
	lsl x22, x22, #1
	and v23.16b, v23.16b, v31.16b
	add x16, x1, x8
	usra v23.2d, v22.2d, #29
	add x17, x10, x20
	and v22.16b, v22.16b, v31.16b
	mul x24, x16, x17
	usra v22.2d, v21.2d, #29
	umulh x17, x16, x17
	and v21.16b, v21.16b, v31.16b
	adds x22, x22, x24
	adc x23, x23, x17
	usra v21.2d, v20.2d, #29
	add x16, x2, x7
	and v20.16b, v20.16b, v31.16b
	add x17, x11, x19
	usra v20.2d, v19.2d, #29
	mul x24, x16, x17
	and v19.16b, v19.16b, v31.16b
	umulh x17, x16, x17
	usra v19.2d, v18.2d, #29
	adds x22, x22, x24
	and v18.16b, v18.16b, v31.16b
	adc x23, x23, x17
	usra v18.2d, v8.2d, #29
	add x16, x3, x6
	and v8.16b, v8.16b, v31.16b
	add x17, x12, x15
	mul x24, x16, x17
	usra v8.2d, v7.2d, #29
	umulh x17, x16, x17
	and v7.16b, v7.16b, v31.16b
	adds x22, x22, x24
	usra v7.2d, v6.2d, #29
	adc x23, x23, x17
	and v6.16b, v6.16b, v31.16b
	add x16, x4, x5
	usra v6.2d, v5.2d, #29
	add x17, x13, x14
	and v5.16b, v5.16b, v31.16b
	mul x24, x16, x17
	usra v5.2d, v4.2d, #29
	umulh x17, x16, x17
	and v4.16b, v4.16b, v31.16b
	adds x22, x22, x24
	adc x23, x23, x17
	usra v4.2d, v3.2d, #29
	ldp x16, x17, [x0, #256]
	and v3.16b, v3.16b, v31.16b
	subs x22, x22, x16
	usra v3.2d, v2.2d, #29
	sbc x23, x23, x17
	and v2.16b, v2.16b, v31.16b
	adds x22, x22, x25
	usra v2.2d, v1.2d, #29
	adc x23, x23, x26
	and v1.16b, v1.16b, v31.16b
	and x16, x22, x28
	usra v1.2d, v0.2d, #29
	extr x25, x23, x22, #58
	and v0.16b, v0.16b, v31.16b
	str x16, [x0, #488]
	lsr x26, x23, #58
	add v0.2d, v0.2d, v27.2d
	ldp x22, x23, [x0, #64]
	shl v1.2d, v1.2d, #29
	extr x23, x23, x22, #63
	add v0.2d, v0.2d, v1.2d
	lsl x22, x22, #1
	shl v3.2d, v3.2d, #29
	add x16, x1, x9
	add v2.2d, v2.2d, v3.2d
	add x17, x10, x21
	shl v5.2d, v5.2d, #29
	mul x24, x16, x17
	add v4.2d, v4.2d, v5.2d
	umulh x17, x16, x17
	shl v7.2d, v7.2d, #29
	adds x22, x22, x24
	adc x23, x23, x17
	add v6.2d, v6.2d, v7.2d
	add x16, x2, x8
	shl v18.2d, v18.2d, #29
	add x17, x11, x20
	add v8.2d, v8.2d, v18.2d
	mul x24, x16, x17
	shl v20.2d, v20.2d, #29
	umulh x17, x16, x17
	add v19.2d, v19.2d, v20.2d
	adds x22, x22, x24
	shl v22.2d, v22.2d, #29
	adc x23, x23, x17
	add v21.2d, v21.2d, v22.2d
	add x16, x3, x7
	shl v24.2d, v24.2d, #29
	add x17, x12, x19
	mul x24, x16, x17
	add v23.2d, v23.2d, v24.2d
	umulh x17, x16, x17
	shl v26.2d, v26.2d, #29
	adds x22, x22, x24
	add v25.2d, v25.2d, v26.2d
	adc x23, x23, x17
	zip1 v27.2d, v0.2d, v2.2d
	add x16, x4, x6
	zip2 v28.2d, v0.2d, v2.2d
	add x17, x13, x15
	str q27, [x0, #576]
	mul x24, x16, x17
	str q28, [x0, #720]
	umulh x17, x16, x17
	zip1 v27.2d, v4.2d, v6.2d
	adds x22, x22, x24
	adc x23, x23, x17
	zip2 v28.2d, v4.2d, v6.2d
	ldp x16, x17, [x0, #272]
	str q27, [x0, #592]
	subs x22, x22, x16
	str q28, [x0, #736]
	sbc x23, x23, x17
	zip1 v27.2d, v8.2d, v19.2d
	adds x22, x22, x25
	zip2 v28.2d, v8.2d, v19.2d
	adc x23, x23, x26
	str q27, [x0, #608]
	and x16, x22, x28
	str q28, [x0, #752]
	extr x25, x23, x22, #58
	zip1 v27.2d, v21.2d, v23.2d
	str x16, [x0, #496]
	lsr x26, x23, #58
	zip2 v28.2d, v21.2d, v23.2d
	ldp x16, x17, [x0, #432]
	str q27, [x0, #624]
	extr x26, x26, x25, #57
	str q28, [x0, #768]
	lsl x25, x25, #1
	zip1 v27.2d, v25.2d, v25.2d
	and x25, x25, x28
	zip2 v28.2d, v25.2d, v25.2d
	add x16, x16, x25
	str q27, [x0, #640]
	add x17, x17, x26
	str q28, [x0, #784]
	stp x16, x17, [x0, #432]
	ldr q9, [x0, #288]
	ldr q12, [x0, #4672]
	add v9.2d, v9.2d, v12.2d
	ldr q12, [x0, #576]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #720]
	shl v10.2d, v10.2d, #1
	trn1 v0.2d, v9.2d, v10.2d
	trn2 v1.2d, v9.2d, v10.2d
	ldr q9, [x0, #304]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #592]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #736]
	shl v10.2d, v10.2d, #1
	trn1 v2.2d, v9.2d, v10.2d
	trn2 v3.2d, v9.2d, v10.2d
	ldr q9, [x0, #320]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #608]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #752]
	shl v10.2d, v10.2d, #1
	trn1 v4.2d, v9.2d, v10.2d
	trn2 v5.2d, v9.2d, v10.2d
	ldr q9, [x0, #336]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #624]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #768]
	shl v10.2d, v10.2d, #1
	trn1 v6.2d, v9.2d, v10.2d
	trn2 v7.2d, v9.2d, v10.2d
	ldr q9, [x0, #352]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #640]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #784]
	shl v10.2d, v10.2d, #1
	trn1 v8.2d, v9.2d, v10.2d
	ushr v18.2d, v8.2d, #58
	shl v18.2d, v18.2d, #1
	and v8.16b, v8.16b, v30.16b
	usra v8.2d, v7.2d, #58
	and v7.16b, v7.16b, v30.16b
	usra v7.2d, v6.2d, #58
	and v6.16b, v6.16b, v30.16b
	usra v6.2d, v5.2d, #58
	and v5.16b, v5.16b, v30.16b
	usra v5.2d, v4.2d, #58
	and v4.16b, v4.16b, v30.16b
	usra v4.2d, v3.2d, #58
	and v3.16b, v3.16b, v30.16b
	usra v3.2d, v2.2d, #58
	and v2.16b, v2.16b, v30.16b
	usra v2.2d, v1.2d, #58
	and v1.16b, v1.16b, v30.16b
	usra v1.2d, v0.2d, #58
	and v0.16b, v0.16b, v30.16b
	add v0.2d, v0.2d, v18.2d
	ushr v9.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	uzp1 v0.4s, v0.4s, v9.4s
	ushr v10.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	uzp1 v1.4s, v1.4s, v10.4s
	ushr v11.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	uzp1 v2.4s, v2.4s, v11.4s
	ushr v12.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	uzp1 v3.4s, v3.4s, v12.4s
	ushr v13.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	uzp1 v4.4s, v4.4s, v13.4s
	ushr v14.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	uzp1 v5.4s, v5.4s, v14.4s
	ushr v15.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	uzp1 v6.4s, v6.4s, v15.4s
	ushr v16.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	uzp1 v7.4s, v7.4s, v16.4s
	ushr v17.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	uzp1 v8.4s, v8.4s, v17.4s
	str q0, [x0, #4096]
	shl v27.4s, v0.4s, #1
	str q27, [x0, #4240]
	str q1, [x0, #4112]
	shl v27.4s, v1.4s, #1
	str q27, [x0, #4256]
	str q2, [x0, #4128]
	shl v27.4s, v2.4s, #1
	str q27, [x0, #4272]
	str q3, [x0, #4144]
	shl v27.4s, v3.4s, #1
	str q27, [x0, #4288]
	str q4, [x0, #4160]
	shl v27.4s, v4.4s, #1
	str q27, [x0, #4304]
	str q5, [x0, #4176]
	shl v27.4s, v5.4s, #1
	str q27, [x0, #4320]
	str q6, [x0, #4192]
	shl v27.4s, v6.4s, #1
	str q27, [x0, #4336]
	str q7, [x0, #4208]
	shl v27.4s, v7.4s, #1
	str q27, [x0, #4352]
	str q8, [x0, #4224]
	shl v27.4s, v8.4s, #1
	str q27, [x0, #4368]
	ldr q9, [x0, #288]
	ldr q12, [x0, #576]
	add v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #720]
	shl v10.2d, v10.2d, #1
	trn1 v0.2d, v9.2d, v10.2d
	trn2 v1.2d, v9.2d, v10.2d
	ldr q9, [x0, #304]
	ldr q12, [x0, #592]
	add v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #736]
	shl v10.2d, v10.2d, #1
	trn1 v2.2d, v9.2d, v10.2d
	trn2 v3.2d, v9.2d, v10.2d
	ldr q9, [x0, #320]
	ldr q12, [x0, #608]
	add v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #752]
	shl v10.2d, v10.2d, #1
	trn1 v4.2d, v9.2d, v10.2d
	trn2 v5.2d, v9.2d, v10.2d
	ldr q9, [x0, #336]
	ldr q12, [x0, #624]
	add v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #768]
	shl v10.2d, v10.2d, #1
	trn1 v6.2d, v9.2d, v10.2d
	trn2 v7.2d, v9.2d, v10.2d
	ldr q9, [x0, #352]
	ldr q12, [x0, #640]
	add v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #784]
	shl v10.2d, v10.2d, #1
	trn1 v8.2d, v9.2d, v10.2d
	ushr v18.2d, v8.2d, #58
	shl v18.2d, v18.2d, #1
	and v8.16b, v8.16b, v30.16b
	usra v8.2d, v7.2d, #58
	and v7.16b, v7.16b, v30.16b
	usra v7.2d, v6.2d, #58
	and v6.16b, v6.16b, v30.16b
	usra v6.2d, v5.2d, #58
	and v5.16b, v5.16b, v30.16b
	usra v5.2d, v4.2d, #58
	and v4.16b, v4.16b, v30.16b
	usra v4.2d, v3.2d, #58
	and v3.16b, v3.16b, v30.16b
	usra v3.2d, v2.2d, #58
	and v2.16b, v2.16b, v30.16b
	usra v2.2d, v1.2d, #58
	and v1.16b, v1.16b, v30.16b
	usra v1.2d, v0.2d, #58
	and v0.16b, v0.16b, v30.16b
	add v0.2d, v0.2d, v18.2d
	ushr v9.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	uzp1 v0.4s, v0.4s, v9.4s
	ushr v10.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	uzp1 v1.4s, v1.4s, v10.4s
	ushr v11.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	uzp1 v2.4s, v2.4s, v11.4s
	ushr v12.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	uzp1 v3.4s, v3.4s, v12.4s
	ushr v13.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	uzp1 v4.4s, v4.4s, v13.4s
	ushr v14.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	uzp1 v5.4s, v5.4s, v14.4s
	ushr v15.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	uzp1 v6.4s, v6.4s, v15.4s
	ushr v16.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	uzp1 v7.4s, v7.4s, v16.4s
	ushr v17.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	uzp1 v8.4s, v8.4s, v17.4s
	add x27, x0, #720
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	lsl x10, x10, #2
	lsl x11, x11, #2
	lsl x12, x12, #2
	lsl x13, x13, #2
	lsl x14, x14, #2
	lsl x15, x15, #2
	lsl x19, x19, #2
	lsl x20, x20, #2
	lsl x21, x21, #2
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	mul x25, x1, x10
	ext v9.16b, v8.16b, v0.16b, #8
	ext v10.16b, v0.16b, v1.16b, #8
	umulh x26, x1, x10
	ext v11.16b, v1.16b, v2.16b, #8
	stp x25, x26, [x0, #0]
	ext v12.16b, v2.16b, v3.16b, #8
	mul x16, x2, x11
	ext v13.16b, v3.16b, v4.16b, #8
	umulh x17, x2, x11
	ext v14.16b, v4.16b, v5.16b, #8
	stp x16, x17, [x0, #16]
	ext v15.16b, v5.16b, v6.16b, #8
	ext v16.16b, v6.16b, v7.16b, #8
	adds x25, x25, x16
	ext v17.16b, v7.16b, v8.16b, #8
	adc x26, x26, x17
	ldr q27, [x0, #4096]
	mul x16, x3, x12
	umull v18.2d, v27.2s, v0.2s
	umulh x17, x3, x12
	umull v19.2d, v27.2s, v10.2s
	stp x16, x17, [x0, #32]
	umull v20.2d, v27.2s, v1.2s
	adds x25, x25, x16
	umull v21.2d, v27.2s, v11.2s
	umull v22.2d, v27.2s, v2.2s
	adc x26, x26, x17
	umull v23.2d, v27.2s, v12.2s
	mul x16, x4, x13
	umull v24.2d, v27.2s, v3.2s
	umulh x17, x4, x13
	umull v25.2d, v27.2s, v13.2s
	stp x16, x17, [x0, #48]
	umull v26.2d, v27.2s, v4.2s
	adds x25, x25, x16
	umlal2 v19.2d, v27.4s, v9.4s
	umlal2 v20.2d, v27.4s, v0.4s
	adc x26, x26, x17
	umlal2 v21.2d, v27.4s, v10.4s
	mul x16, x5, x14
	umlal2 v22.2d, v27.4s, v1.4s
	umulh x17, x5, x14
	umlal2 v23.2d, v27.4s, v11.4s
	stp x16, x17, [x0, #64]
	umlal2 v24.2d, v27.4s, v2.4s
	adds x25, x25, x16
	umlal2 v25.2d, v27.4s, v12.4s
	adc x26, x26, x17
	umlal2 v26.2d, v27.4s, v3.4s
	ldr q27, [x0, #4240]
	mul x16, x6, x15
	umlal2 v18.2d, v27.4s, v8.4s
	umulh x17, x6, x15
	ldr q27, [x0, #4112]
	stp x16, x17, [x0, #80]
	umlal v20.2d, v27.2s, v0.2s
	adds x25, x25, x16
	umlal v21.2d, v27.2s, v10.2s
	adc x26, x26, x17
	umlal v22.2d, v27.2s, v1.2s
	mul x16, x7, x19
	umlal v23.2d, v27.2s, v11.2s
	umlal v24.2d, v27.2s, v2.2s
	umulh x17, x7, x19
	umlal v25.2d, v27.2s, v12.2s
	stp x16, x17, [x0, #96]
	umlal v26.2d, v27.2s, v3.2s
	adds x25, x25, x16
	umlal2 v21.2d, v27.4s, v9.4s
	adc x26, x26, x17
	umlal2 v22.2d, v27.4s, v0.4s
	mul x16, x8, x20
	umlal2 v23.2d, v27.4s, v10.4s
	umlal2 v24.2d, v27.4s, v1.4s
	umulh x17, x8, x20
	umlal2 v25.2d, v27.4s, v11.4s
	stp x16, x17, [x0, #112]
	umlal2 v26.2d, v27.4s, v2.4s
	adds x25, x25, x16
	ldr q27, [x0, #4256]
	adc x26, x26, x17
	umlal v18.2d, v27.2s, v8.2s
	mul x16, x9, x21
	umlal v19.2d, v27.2s, v9.2s
	umulh x17, x9, x21
	umlal2 v18.2d, v27.4s, v7.4s
	umlal2 v19.2d, v27.4s, v17.4s
	stp x16, x17, [x0, #128]
	umlal2 v20.2d, v27.4s, v8.4s
	adds x25, x25, x16
	ldr q27, [x0, #4128]
	adc x26, x26, x17
	umlal v22.2d, v27.2s, v0.2s
	adds x25, x25, x25
	umlal v23.2d, v27.2s, v10.2s
	adc x26, x26, x26
	umlal v24.2d, v27.2s, v1.2s
	ldp x16, x17, [x0, #0]
	umlal v25.2d, v27.2s, v11.2s
	umlal v26.2d, v27.2s, v2.2s
	subs x25, x25, x16
	umlal2 v23.2d, v27.4s, v9.4s
	sbc x26, x26, x17
	umlal2 v24.2d, v27.4s, v0.4s
	stp x25, x26, [x0, #144]
	umlal2 v25.2d, v27.4s, v10.4s
	ldp x16, x17, [x0, #16]
	umlal2 v26.2d, v27.4s, v1.4s
	subs x25, x25, x16
	ldr q27, [x0, #4272]
	umlal v18.2d, v27.2s, v7.2s
	sbc x26, x26, x17
	umlal v19.2d, v27.2s, v17.2s
	stp x25, x26, [x0, #160]
	umlal v20.2d, v27.2s, v8.2s
	ldp x16, x17, [x0, #32]
	umlal v21.2d, v27.2s, v9.2s
	subs x25, x25, x16
	umlal2 v18.2d, v27.4s, v6.4s
	sbc x26, x26, x17
	umlal2 v19.2d, v27.4s, v16.4s
	stp x25, x26, [x0, #176]
	umlal2 v20.2d, v27.4s, v7.4s
	umlal2 v21.2d, v27.4s, v17.4s
	ldp x16, x17, [x0, #48]
	umlal2 v22.2d, v27.4s, v8.4s
	subs x25, x25, x16
	ldr q27, [x0, #4144]
	sbc x26, x26, x17
	umlal v24.2d, v27.2s, v0.2s
	stp x25, x26, [x0, #192]
	umlal v25.2d, v27.2s, v10.2s
	ldp x16, x17, [x0, #64]
	umlal v26.2d, v27.2s, v1.2s
	subs x25, x25, x16
	umlal2 v25.2d, v27.4s, v9.4s
	umlal2 v26.2d, v27.4s, v0.4s
	sbc x26, x26, x17
	ldr q27, [x0, #4288]
	stp x25, x26, [x0, #208]
	umlal v18.2d, v27.2s, v6.2s
	ldp x16, x17, [x0, #80]
	umlal v19.2d, v27.2s, v16.2s
	subs x25, x25, x16
	umlal v20.2d, v27.2s, v7.2s
	sbc x26, x26, x17
	umlal v21.2d, v27.2s, v17.2s
	umlal v22.2d, v27.2s, v8.2s
	stp x25, x26, [x0, #224]
	umlal v23.2d, v27.2s, v9.2s
	ldp x16, x17, [x0, #96]
	umlal2 v18.2d, v27.4s, v5.4s
	subs x25, x25, x16
	umlal2 v19.2d, v27.4s, v15.4s
	sbc x26, x26, x17
	umlal2 v20.2d, v27.4s, v6.4s
	stp x25, x26, [x0, #240]
	umlal2 v21.2d, v27.4s, v16.4s
	ldp x16, x17, [x0, #112]
	umlal2 v22.2d, v27.4s, v7.4s
	umlal2 v23.2d, v27.4s, v17.4s
	subs x25, x25, x16
	umlal2 v24.2d, v27.4s, v8.4s
	sbc x26, x26, x17
	ldr q27, [x0, #4160]
	stp x25, x26, [x0, #256]
	umlal v26.2d, v27.2s, v0.2s
	ldp x16, x17, [x0, #128]
	ldr q27, [x0, #4304]
	subs x25, x25, x16
	umlal v18.2d, v27.2s, v5.2s
	sbc x26, x26, x17
	umlal v19.2d, v27.2s, v15.2s
	umlal v20.2d, v27.2s, v6.2s
	stp x25, x26, [x0, #272]
	umlal v21.2d, v27.2s, v16.2s
	ldp x22, x23, [x0, #0]
	umlal v22.2d, v27.2s, v7.2s
	add x16, x2, x9
	umlal v23.2d, v27.2s, v17.2s
	add x17, x11, x21
	umlal v24.2d, v27.2s, v8.2s
	mul x24, x16, x17
	umlal v25.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v4.4s
	umulh x17, x16, x17
	umlal2 v19.2d, v27.4s, v14.4s
	adds x22, x22, x24
	umlal2 v20.2d, v27.4s, v5.4s
	adc x23, x23, x17
	umlal2 v21.2d, v27.4s, v15.4s
	add x16, x3, x8
	umlal2 v22.2d, v27.4s, v6.4s
	add x17, x12, x20
	umlal2 v23.2d, v27.4s, v16.4s
	mul x24, x16, x17
	umlal2 v24.2d, v27.4s, v7.4s
	umlal2 v25.2d, v27.4s, v17.4s
	umulh x17, x16, x17
	umlal2 v26.2d, v27.4s, v8.4s
	adds x22, x22, x24
	ldr q27, [x0, #4320]
	adc x23, x23, x17
	umlal v18.2d, v27.2s, v4.2s
	add x16, x4, x7
	umlal v19.2d, v27.2s, v14.2s
	add x17, x13, x19
	umlal v20.2d, v27.2s, v5.2s
	mul x24, x16, x17
	umlal v21.2d, v27.2s, v15.2s
	umlal v22.2d, v27.2s, v6.2s
	umulh x17, x16, x17
	umlal v23.2d, v27.2s, v16.2s
	adds x22, x22, x24
	umlal v24.2d, v27.2s, v7.2s
	adc x23, x23, x17
	umlal v25.2d, v27.2s, v17.2s
	add x16, x5, x6
	umlal v26.2d, v27.2s, v8.2s
	add x17, x14, x15
	umlal2 v18.2d, v27.4s, v3.4s
	umlal2 v19.2d, v27.4s, v13.4s
	mul x24, x16, x17
	umlal2 v20.2d, v27.4s, v4.4s
	umulh x17, x16, x17
	umlal2 v21.2d, v27.4s, v14.4s
	adds x22, x22, x24
	umlal2 v22.2d, v27.4s, v5.4s
	adc x23, x23, x17
	umlal2 v23.2d, v27.4s, v15.4s
	extr x23, x23, x22, #63
	umlal2 v24.2d, v27.4s, v6.4s
	lsl x22, x22, #1
	umlal2 v25.2d, v27.4s, v16.4s
	umlal2 v26.2d, v27.4s, v7.4s
	ldp x16, x17, [x0, #144]
	ldr q27, [x0, #4336]
	subs x22, x22, x16
	umlal v18.2d, v27.2s, v3.2s
	sbc x23, x23, x17
	umlal v19.2d, v27.2s, v13.2s
	and x16, x22, x28
	umlal v20.2d, v27.2s, v4.2s
	extr x25, x23, x22, #58
	umlal v21.2d, v27.2s, v14.2s
	umlal v22.2d, v27.2s, v5.2s
	str x16, [x0, #360]
	umlal v23.2d, v27.2s, v15.2s
	lsr x26, x23, #58
	umlal v24.2d, v27.2s, v6.2s
	ldp x22, x23, [x0, #80]
	umlal v25.2d, v27.2s, v16.2s
	extr x23, x23, x22, #63
	umlal v26.2d, v27.2s, v7.2s
	lsl x22, x22, #1
	umlal2 v18.2d, v27.4s, v2.4s
	add x16, x3, x9
	umlal2 v19.2d, v27.4s, v12.4s
	umlal2 v20.2d, v27.4s, v3.4s
	add x17, x12, x21
	umlal2 v21.2d, v27.4s, v13.4s
	mul x24, x16, x17
	umlal2 v22.2d, v27.4s, v4.4s
	umulh x17, x16, x17
	umlal2 v23.2d, v27.4s, v14.4s
	adds x22, x22, x24
	umlal2 v24.2d, v27.4s, v5.4s
	adc x23, x23, x17
	umlal2 v25.2d, v27.4s, v15.4s
	add x16, x4, x8
	umlal2 v26.2d, v27.4s, v6.4s
	ldr q27, [x0, #4352]
	add x17, x13, x20
	umlal v18.2d, v27.2s, v2.2s
	mul x24, x16, x17
	umlal v19.2d, v27.2s, v12.2s
	umulh x17, x16, x17
	umlal v20.2d, v27.2s, v3.2s
	adds x22, x22, x24
	umlal v21.2d, v27.2s, v13.2s
	adc x23, x23, x17
	umlal v22.2d, v27.2s, v4.2s
	umlal v23.2d, v27.2s, v14.2s
	add x16, x5, x7
	umlal v24.2d, v27.2s, v5.2s
	add x17, x14, x19
	umlal v25.2d, v27.2s, v15.2s
	mul x24, x16, x17
	umlal v26.2d, v27.2s, v6.2s
	umulh x17, x16, x17
	umlal2 v18.2d, v27.4s, v1.4s
	adds x22, x22, x24
	umlal2 v19.2d, v27.4s, v11.4s
	adc x23, x23, x17
	umlal2 v20.2d, v27.4s, v2.4s
	umlal2 v21.2d, v27.4s, v12.4s
	extr x23, x23, x22, #63
	umlal2 v22.2d, v27.4s, v3.4s
	lsl x22, x22, #1
	umlal2 v23.2d, v27.4s, v13.4s
	add x16, x1, x2
	umlal2 v24.2d, v27.4s, v4.4s
	add x17, x10, x11
	umlal2 v25.2d, v27.4s, v14.4s
	mul x24, x16, x17
	umlal2 v26.2d, v27.4s, v5.4s
	umulh x17, x16, x17
	ldr q27, [x0, #4368]
	umlal v18.2d, v27.2s, v1.2s
	adds x22, x22, x24
	umlal v19.2d, v27.2s, v11.2s
	adc x23, x23, x17
	umlal v20.2d, v27.2s, v2.2s
	ldp x16, x17, [x0, #160]
	umlal v21.2d, v27.2s, v12.2s
	subs x22, x22, x16
	umlal v22.2d, v27.2s, v3.2s
	sbc x23, x23, x17
	umlal v23.2d, v27.2s, v13.2s
	umlal v24.2d, v27.2s, v4.2s
	adds x22, x22, x25
	umlal v25.2d, v27.2s, v14.2s
	adc x23, x23, x26
	umlal v26.2d, v27.2s, v5.2s
	and x16, x22, x28
	umlal2 v18.2d, v27.4s, v0.4s
	extr x25, x23, x22, #58
	umlal2 v19.2d, v27.4s, v10.4s
	str x16, [x0, #368]
	umlal2 v20.2d, v27.4s, v1.4s
	lsr x26, x23, #58
	umlal2 v21.2d, v27.4s, v11.4s
	umlal2 v22.2d, v27.4s, v2.4s
	ldp x22, x23, [x0, #16]
	umlal2 v23.2d, v27.4s, v12.4s
	add x16, x4, x9
	umlal2 v24.2d, v27.4s, v3.4s
	add x17, x13, x21
	umlal2 v25.2d, v27.4s, v13.4s
	mul x24, x16, x17
	umlal2 v26.2d, v27.4s, v4.4s
	umulh x17, x16, x17
	str q18, [x0, #4528]
	adds x22, x22, x24
	str q19, [x0, #4544]
	str q20, [x0, #4560]
	adc x23, x23, x17
	str q21, [x0, #4576]
	add x16, x5, x8
	str q22, [x0, #4592]
	add x17, x14, x20
	str q23, [x0, #4608]
	mul x24, x16, x17
	str q24, [x0, #4624]
	umulh x17, x16, x17
	str q25, [x0, #4640]
	str q26, [x0, #4656]
	adds x22, x22, x24
	ldr q27, [x0, #4096]
	adc x23, x23, x17
	umull v18.2d, v27.2s, v14.2s
	add x16, x6, x7
	umull v19.2d, v27.2s, v5.2s
	add x17, x15, x19
	umull v20.2d, v27.2s, v15.2s
	mul x24, x16, x17
	umull v21.2d, v27.2s, v6.2s
	umulh x17, x16, x17
	umull v22.2d, v27.2s, v16.2s
	umull v23.2d, v27.2s, v7.2s
	adds x22, x22, x24
	umull v24.2d, v27.2s, v17.2s
	adc x23, x23, x17
	umull v25.2d, v27.2s, v8.2s
	extr x23, x23, x22, #63
	umull v26.2d, v27.2s, v9.2s
	lsl x22, x22, #1
	umlal2 v18.2d, v27.4s, v13.4s
	add x16, x1, x3
	umlal2 v19.2d, v27.4s, v4.4s
	add x17, x10, x12
	umlal2 v20.2d, v27.4s, v14.4s
	umlal2 v21.2d, v27.4s, v5.4s
	mul x24, x16, x17
	umlal2 v22.2d, v27.4s, v15.4s
	umulh x17, x16, x17
	umlal2 v23.2d, v27.4s, v6.4s
	adds x22, x22, x24
	umlal2 v24.2d, v27.4s, v16.4s
	adc x23, x23, x17
	umlal2 v25.2d, v27.4s, v7.4s
	ldp x16, x17, [x0, #176]
	umlal2 v26.2d, v27.4s, v17.4s
	ldr q27, [x0, #4112]
	subs x22, x22, x16
	umlal v18.2d, v27.2s, v13.2s
	sbc x23, x23, x17
	umlal v19.2d, v27.2s, v4.2s
	adds x22, x22, x25
	umlal v20.2d, v27.2s, v14.2s
	adc x23, x23, x26
	umlal v21.2d, v27.2s, v5.2s
	and x16, x22, x28
	umlal v22.2d, v27.2s, v15.2s
	extr x25, x23, x22, #58
	umlal v23.2d, v27.2s, v6.2s
	umlal v24.2d, v27.2s, v16.2s
	str x16, [x0, #376]
	umlal v25.2d, v27.2s, v7.2s
	lsr x26, x23, #58
	umlal v26.2d, v27.2s, v17.2s
	ldp x22, x23, [x0, #96]
	umlal2 v18.2d, v27.4s, v12.4s
	extr x23, x23, x22, #63
	umlal2 v19.2d, v27.4s, v3.4s
	lsl x22, x22, #1
	umlal2 v20.2d, v27.4s, v13.4s
	add x16, x5, x9
	umlal2 v21.2d, v27.4s, v4.4s
	umlal2 v22.2d, v27.4s, v14.4s
	add x17, x14, x21
	umlal2 v23.2d, v27.4s, v5.4s
	mul x24, x16, x17
	umlal2 v24.2d, v27.4s, v15.4s
	umulh x17, x16, x17
	umlal2 v25.2d, v27.4s, v6.4s
	adds x22, x22, x24
	umlal2 v26.2d, v27.4s, v16.4s
	adc x23, x23, x17
	ldr q27, [x0, #4128]
	umlal v18.2d, v27.2s, v12.2s
	add x16, x6, x8
	umlal v19.2d, v27.2s, v3.2s
	add x17, x15, x20
	umlal v20.2d, v27.2s, v13.2s
	mul x24, x16, x17
	umlal v21.2d, v27.2s, v4.2s
	umulh x17, x16, x17
	umlal v22.2d, v27.2s, v14.2s
	adds x22, x22, x24
	umlal v23.2d, v27.2s, v5.2s
	adc x23, x23, x17
	umlal v24.2d, v27.2s, v15.2s
	umlal v25.2d, v27.2s, v6.2s
	extr x23, x23, x22, #63
	umlal v26.2d, v27.2s, v16.2s
	lsl x22, x22, #1
	umlal2 v18.2d, v27.4s, v11.4s
	add x16, x1, x4
	umlal2 v19.2d, v27.4s, v2.4s
	add x17, x10, x13
	umlal2 v20.2d, v27.4s, v12.4s
	mul x24, x16, x17
	umlal2 v21.2d, v27.4s, v3.4s
	umulh x17, x16, x17
	umlal2 v22.2d, v27.4s, v13.4s
	umlal2 v23.2d, v27.4s, v4.4s
	adds x22, x22, x24
	umlal2 v24.2d, v27.4s, v14.4s
	adc x23, x23, x17
	umlal2 v25.2d, v27.4s, v5.4s
	add x16, x2, x3
	umlal2 v26.2d, v27.4s, v15.4s
	add x17, x11, x12
	ldr q27, [x0, #4144]
	mul x24, x16, x17
	umlal v18.2d, v27.2s, v11.2s
	umlal v19.2d, v27.2s, v2.2s
	umulh x17, x16, x17
	umlal v20.2d, v27.2s, v12.2s
	adds x22, x22, x24
	umlal v21.2d, v27.2s, v3.2s
	adc x23, x23, x17
	umlal v22.2d, v27.2s, v13.2s
	ldp x16, x17, [x0, #192]
	umlal v23.2d, v27.2s, v4.2s
	subs x22, x22, x16
	umlal v24.2d, v27.2s, v14.2s
	sbc x23, x23, x17
	umlal v25.2d, v27.2s, v5.2s
	umlal v26.2d, v27.2s, v15.2s
	adds x22, x22, x25
	umlal2 v18.2d, v27.4s, v10.4s
	adc x23, x23, x26
	umlal2 v19.2d, v27.4s, v1.4s
	and x16, x22, x28
	umlal2 v20.2d, v27.4s, v11.4s
	extr x25, x23, x22, #58
	umlal2 v21.2d, v27.4s, v2.4s
	str x16, [x0, #384]
	umlal2 v22.2d, v27.4s, v12.4s
	umlal2 v23.2d, v27.4s, v3.4s
	lsr x26, x23, #58
	umlal2 v24.2d, v27.4s, v13.4s
	ldp x22, x23, [x0, #32]
	umlal2 v25.2d, v27.4s, v4.4s
	add x16, x6, x9
	umlal2 v26.2d, v27.4s, v14.4s
	add x17, x15, x21
	ldr q27, [x0, #4160]
	mul x24, x16, x17
	umlal v18.2d, v27.2s, v10.2s
	umulh x17, x16, x17
	umlal v19.2d, v27.2s, v1.2s
	umlal v20.2d, v27.2s, v11.2s
	adds x22, x22, x24
	umlal v21.2d, v27.2s, v2.2s
	adc x23, x23, x17
	umlal v22.2d, v27.2s, v12.2s
	add x16, x7, x8
	umlal v23.2d, v27.2s, v3.2s
	add x17, x19, x20
	umlal v24.2d, v27.2s, v13.2s
	mul x24, x16, x17
	umlal v25.2d, v27.2s, v4.2s
	umulh x17, x16, x17
	umlal v26.2d, v27.2s, v14.2s
	umlal2 v18.2d, v27.4s, v9.4s
	adds x22, x22, x24
	umlal2 v19.2d, v27.4s, v0.4s
	adc x23, x23, x17
	umlal2 v20.2d, v27.4s, v10.4s
	extr x23, x23, x22, #63
	umlal2 v21.2d, v27.4s, v1.4s
	lsl x22, x22, #1
	umlal2 v22.2d, v27.4s, v11.4s
	add x16, x1, x5
	umlal2 v23.2d, v27.4s, v2.4s
	umlal2 v24.2d, v27.4s, v12.4s
	add x17, x10, x14
	umlal2 v25.2d, v27.4s, v3.4s
	mul x24, x16, x17
	umlal2 v26.2d, v27.4s, v13.4s
	umulh x17, x16, x17
	ldr q27, [x0, #4176]
	adds x22, x22, x24
	umlal v19.2d, v27.2s, v0.2s
	adc x23, x23, x17
	umlal v20.2d, v27.2s, v10.2s
	add x16, x2, x4
	umlal v21.2d, v27.2s, v1.2s
	umlal v22.2d, v27.2s, v11.2s
	add x17, x11, x13
	umlal v23.2d, v27.2s, v2.2s
	mul x24, x16, x17
	umlal v24.2d, v27.2s, v12.2s
	umulh x17, x16, x17
	umlal v25.2d, v27.2s, v3.2s
	adds x22, x22, x24
	umlal v26.2d, v27.2s, v13.2s
	adc x23, x23, x17
	umlal2 v20.2d, v27.4s, v9.4s
	ldp x16, x17, [x0, #208]
	umlal2 v21.2d, v27.4s, v0.4s
	umlal2 v22.2d, v27.4s, v10.4s
	subs x22, x22, x16
	umlal2 v23.2d, v27.4s, v1.4s
	sbc x23, x23, x17
	umlal2 v24.2d, v27.4s, v11.4s
	adds x22, x22, x25
	umlal2 v25.2d, v27.4s, v2.4s
	adc x23, x23, x26
	umlal2 v26.2d, v27.4s, v12.4s
	and x16, x22, x28
	ldr q27, [x0, #4320]
	umlal v18.2d, v27.2s, v9.2s
	extr x25, x23, x22, #58
	umlal2 v18.2d, v27.4s, v17.4s
	str x16, [x0, #392]
	umlal2 v19.2d, v27.4s, v8.4s
	lsr x26, x23, #58
	ldr q27, [x0, #4192]
	ldp x22, x23, [x0, #112]
	umlal v21.2d, v27.2s, v0.2s
	extr x23, x23, x22, #63
	umlal v22.2d, v27.2s, v10.2s
	lsl x22, x22, #1
	umlal v23.2d, v27.2s, v1.2s
	umlal v24.2d, v27.2s, v11.2s
	add x16, x7, x9
	umlal v25.2d, v27.2s, v2.2s
	add x17, x19, x21
	umlal v26.2d, v27.2s, v12.2s
	mul x24, x16, x17
	umlal2 v22.2d, v27.4s, v9.4s
	umulh x17, x16, x17
	umlal2 v23.2d, v27.4s, v0.4s
	adds x22, x22, x24
	umlal2 v24.2d, v27.4s, v10.4s
	adc x23, x23, x17
	umlal2 v25.2d, v27.4s, v1.4s
	umlal2 v26.2d, v27.4s, v11.4s
	extr x23, x23, x22, #63
	ldr q27, [x0, #4336]
	lsl x22, x22, #1
	umlal v18.2d, v27.2s, v17.2s
	add x16, x1, x6
	umlal v19.2d, v27.2s, v8.2s
	add x17, x10, x15
	umlal v20.2d, v27.2s, v9.2s
	mul x24, x16, x17
	umlal2 v18.2d, v27.4s, v16.4s
	umlal2 v19.2d, v27.4s, v7.4s
	umulh x17, x16, x17
	umlal2 v20.2d, v27.4s, v17.4s
	adds x22, x22, x24
	umlal2 v21.2d, v27.4s, v8.4s
	adc x23, x23, x17
	ldr q27, [x0, #4208]
	add x16, x2, x5
	umlal v23.2d, v27.2s, v0.2s
	add x17, x11, x14
	umlal v24.2d, v27.2s, v10.2s
	mul x24, x16, x17
	umlal v25.2d, v27.2s, v1.2s
	umlal v26.2d, v27.2s, v11.2s
	umulh x17, x16, x17
	umlal2 v24.2d, v27.4s, v9.4s
	adds x22, x22, x24
	umlal2 v25.2d, v27.4s, v0.4s
	adc x23, x23, x17
	umlal2 v26.2d, v27.4s, v10.4s
	add x16, x3, x4
	ldr q27, [x0, #4352]
	add x17, x12, x13
	umlal v18.2d, v27.2s, v16.2s
	mul x24, x16, x17
	umlal v19.2d, v27.2s, v7.2s
	umlal v20.2d, v27.2s, v17.2s
	umulh x17, x16, x17
	umlal v21.2d, v27.2s, v8.2s
	adds x22, x22, x24
	umlal v22.2d, v27.2s, v9.2s
	adc x23, x23, x17
	umlal2 v18.2d, v27.4s, v15.4s
	ldp x16, x17, [x0, #224]
	umlal2 v19.2d, v27.4s, v6.4s
	subs x22, x22, x16
	umlal2 v20.2d, v27.4s, v16.4s
	umlal2 v21.2d, v27.4s, v7.4s
	sbc x23, x23, x17
	umlal2 v22.2d, v27.4s, v17.4s
	adds x22, x22, x25
	umlal2 v23.2d, v27.4s, v8.4s
	adc x23, x23, x26
	ldr q27, [x0, #4224]
	and x16, x22, x28
	umlal v25.2d, v27.2s, v0.2s
	extr x25, x23, x22, #58
	umlal v26.2d, v27.2s, v10.2s
	str x16, [x0, #400]
	umlal2 v26.2d, v27.4s, v9.4s
	ldr q27, [x0, #4368]
	lsr x26, x23, #58
	umlal v18.2d, v27.2s, v15.2s
	ldp x22, x23, [x0, #48]
	umlal v19.2d, v27.2s, v6.2s
	add x16, x8, x9
	umlal v20.2d, v27.2s, v16.2s
	add x17, x20, x21
	umlal v21.2d, v27.2s, v7.2s
	mul x24, x16, x17
	umlal v22.2d, v27.2s, v17.2s
	umulh x17, x16, x17
	umlal v23.2d, v27.2s, v8.2s
	umlal v24.2d, v27.2s, v9.2s
	adds x22, x22, x24
	umlal2 v18.2d, v27.4s, v14.4s
	adc x23, x23, x17
	umlal2 v19.2d, v27.4s, v5.4s
	extr x23, x23, x22, #63
	umlal2 v20.2d, v27.4s, v15.4s
	lsl x22, x22, #1
	umlal2 v21.2d, v27.4s, v6.4s
	add x16, x1, x7
	umlal2 v22.2d, v27.4s, v16.4s
	umlal2 v23.2d, v27.4s, v7.4s
	add x17, x10, x19
	umlal2 v24.2d, v27.4s, v17.4s
	mul x24, x16, x17
	umlal2 v25.2d, v27.4s, v8.4s
	umulh x17, x16, x17
	ldr q0, [x0, #4528]
	adds x22, x22, x24
	ldr q1, [x0, #4544]
	adc x23, x23, x17
	ldr q2, [x0, #4560]
	add x16, x2, x6
	ldr q3, [x0, #4576]
	ldr q4, [x0, #4592]
	add x17, x11, x15
	ldr q5, [x0, #4608]
	mul x24, x16, x17
	ldr q6, [x0, #4624]
	umulh x17, x16, x17
	ldr q7, [x0, #4640]
	adds x22, x22, x24
	ldr q8, [x0, #4656]
	adc x23, x23, x17
	ushr v27.2d, v26.2d, #29
	shl v27.2d, v27.2d, #1
	add x16, x3, x5
	and v26.16b, v26.16b, v31.16b
	add x17, x12, x14
	usra v26.2d, v25.2d, #29
	mul x24, x16, x17
	and v25.16b, v25.16b, v31.16b
	umulh x17, x16, x17
	usra v25.2d, v24.2d, #29
	adds x22, x22, x24
	and v24.16b, v24.16b, v31.16b
	adc x23, x23, x17
	usra v24.2d, v23.2d, #29
	and v23.16b, v23.16b, v31.16b
	ldp x16, x17, [x0, #240]
	usra v23.2d, v22.2d, #29
	subs x22, x22, x16
	and v22.16b, v22.16b, v31.16b
	sbc x23, x23, x17
	usra v22.2d, v21.2d, #29
	adds x22, x22, x25
	and v21.16b, v21.16b, v31.16b
	adc x23, x23, x26
	usra v21.2d, v20.2d, #29
	and x16, x22, x28
	and v20.16b, v20.16b, v31.16b
	usra v20.2d, v19.2d, #29
	extr x25, x23, x22, #58
	and v19.16b, v19.16b, v31.16b
	str x16, [x0, #408]
	usra v19.2d, v18.2d, #29
	lsr x26, x23, #58
	and v18.16b, v18.16b, v31.16b
	ldp x22, x23, [x0, #128]
	usra v18.2d, v8.2d, #29
	extr x23, x23, x22, #63
	and v8.16b, v8.16b, v31.16b
	usra v8.2d, v7.2d, #29
	lsl x22, x22, #1
	and v7.16b, v7.16b, v31.16b
	extr x23, x23, x22, #63
	usra v7.2d, v6.2d, #29
	lsl x22, x22, #1
	and v6.16b, v6.16b, v31.16b
	add x16, x1, x8
	usra v6.2d, v5.2d, #29
	add x17, x10, x20
	and v5.16b, v5.16b, v31.16b
	mul x24, x16, x17
	usra v5.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	umulh x17, x16, x17
	usra v4.2d, v3.2d, #29
	adds x22, x22, x24
	and v3.16b, v3.16b, v31.16b
	adc x23, x23, x17
	usra v3.2d, v2.2d, #29
	add x16, x2, x7
	and v2.16b, v2.16b, v31.16b
	add x17, x11, x19
	usra v2.2d, v1.2d, #29
	mul x24, x16, x17
	and v1.16b, v1.16b, v31.16b
	usra v1.2d, v0.2d, #29
	umulh x17, x16, x17
	and v0.16b, v0.16b, v31.16b
	adds x22, x22, x24
	add v0.2d, v0.2d, v27.2d
	adc x23, x23, x17
	ushr v27.2d, v26.2d, #29
	add x16, x3, x6
	shl v27.2d, v27.2d, #1
	add x17, x12, x15
	and v26.16b, v26.16b, v31.16b
	usra v26.2d, v25.2d, #29
	mul x24, x16, x17
	and v25.16b, v25.16b, v31.16b
	umulh x17, x16, x17
	usra v25.2d, v24.2d, #29
	adds x22, x22, x24
	and v24.16b, v24.16b, v31.16b
	adc x23, x23, x17
	usra v24.2d, v23.2d, #29
	add x16, x4, x5
	and v23.16b, v23.16b, v31.16b
	add x17, x13, x14
	usra v23.2d, v22.2d, #29
	and v22.16b, v22.16b, v31.16b
	mul x24, x16, x17
	usra v22.2d, v21.2d, #29
	umulh x17, x16, x17
	and v21.16b, v21.16b, v31.16b
	adds x22, x22, x24
	usra v21.2d, v20.2d, #29
	adc x23, x23, x17
	and v20.16b, v20.16b, v31.16b
	ldp x16, x17, [x0, #256]
	usra v20.2d, v19.2d, #29
	subs x22, x22, x16
	and v19.16b, v19.16b, v31.16b
	usra v19.2d, v18.2d, #29
	sbc x23, x23, x17
	and v18.16b, v18.16b, v31.16b
	adds x22, x22, x25
	usra v18.2d, v8.2d, #29
	adc x23, x23, x26
	and v8.16b, v8.16b, v31.16b
	and x16, x22, x28
	usra v8.2d, v7.2d, #29
	extr x25, x23, x22, #58
	and v7.16b, v7.16b, v31.16b
	usra v7.2d, v6.2d, #29
	str x16, [x0, #416]
	and v6.16b, v6.16b, v31.16b
	lsr x26, x23, #58
	usra v6.2d, v5.2d, #29
	ldp x22, x23, [x0, #64]
	and v5.16b, v5.16b, v31.16b
	extr x23, x23, x22, #63
	usra v5.2d, v4.2d, #29
	lsl x22, x22, #1
	and v4.16b, v4.16b, v31.16b
	add x16, x1, x9
	usra v4.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	add x17, x10, x21
	usra v3.2d, v2.2d, #29
	mul x24, x16, x17
	and v2.16b, v2.16b, v31.16b
	umulh x17, x16, x17
	usra v2.2d, v1.2d, #29
	adds x22, x22, x24
	and v1.16b, v1.16b, v31.16b
	adc x23, x23, x17
	usra v1.2d, v0.2d, #29
	add x16, x2, x8
	and v0.16b, v0.16b, v31.16b
	add v0.2d, v0.2d, v27.2d
	add x17, x11, x20
	shl v1.2d, v1.2d, #29
	mul x24, x16, x17
	add v0.2d, v0.2d, v1.2d
	umulh x17, x16, x17
	shl v3.2d, v3.2d, #29
	adds x22, x22, x24
	add v2.2d, v2.2d, v3.2d
	adc x23, x23, x17
	shl v5.2d, v5.2d, #29
	add v4.2d, v4.2d, v5.2d
	add x16, x3, x7
	shl v7.2d, v7.2d, #29
	add x17, x12, x19
	add v6.2d, v6.2d, v7.2d
	mul x24, x16, x17
	shl v18.2d, v18.2d, #29
	umulh x17, x16, x17
	add v8.2d, v8.2d, v18.2d
	adds x22, x22, x24
	shl v20.2d, v20.2d, #29
	adc x23, x23, x17
	add v19.2d, v19.2d, v20.2d
	shl v22.2d, v22.2d, #29
	add x16, x4, x6
	add v21.2d, v21.2d, v22.2d
	add x17, x13, x15
	shl v24.2d, v24.2d, #29
	mul x24, x16, x17
	add v23.2d, v23.2d, v24.2d
	umulh x17, x16, x17
	shl v26.2d, v26.2d, #29
	adds x22, x22, x24
	add v25.2d, v25.2d, v26.2d
	adc x23, x23, x17
	zip1 v27.2d, v0.2d, v2.2d
	zip2 v28.2d, v0.2d, v2.2d
	ldp x16, x17, [x0, #272]
	str q27, [x0, #576]
	subs x22, x22, x16
	str q28, [x0, #720]
	sbc x23, x23, x17
	zip1 v27.2d, v4.2d, v6.2d
	adds x22, x22, x25
	zip2 v28.2d, v4.2d, v6.2d
	adc x23, x23, x26
	str q27, [x0, #592]
	str q28, [x0, #736]
	and x16, x22, x28
	zip1 v27.2d, v8.2d, v19.2d
	extr x25, x23, x22, #58
	zip2 v28.2d, v8.2d, v19.2d
	str x16, [x0, #424]
	str q27, [x0, #608]
	lsr x26, x23, #58
	str q28, [x0, #752]
	ldp x16, x17, [x0, #360]
	zip1 v27.2d, v21.2d, v23.2d
	extr x26, x26, x25, #57
	zip2 v28.2d, v21.2d, v23.2d
	str q27, [x0, #624]
	lsl x25, x25, #1
	str q28, [x0, #768]
	and x25, x25, x28
	zip1 v27.2d, v25.2d, v25.2d
	add x16, x16, x25
	zip2 v28.2d, v25.2d, v25.2d
	add x17, x17, x26
	str q27, [x0, #640]
	stp x16, x17, [x0, #360]
	str q28, [x0, #784]
	ldr q8, [x0, #4688]
	ldr q9, [x0, #4704]
	ldr q10, [x0, #4720]
	ldr q11, [x0, #4736]
	ldr q12, [x0, #4752]
	ldr q13, [x0, #4768]
	ldr q14, [x0, #4784]
	ldr q15, [x0, #4800]
	ldr q30, [x0, #4816]
	ldr q31, [x0, #4832]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #1
	add x1, x1, x16
	lsl x16, x2, #1
	add x2, x2, x16
	lsl x16, x3, #1
	add x3, x3, x16
	lsl x16, x4, #1
	add x4, x4, x16
	lsl x16, x5, #1
	add x5, x5, x16
	lsl x16, x6, #1
	add x6, x6, x16
	lsl x16, x7, #1
	add x7, x7, x16
	lsl x16, x8, #1
	add x8, x8, x16
	lsl x16, x9, #1
	add x9, x9, x16
	add x27, x0, #288
	add x10, x1, x1
	add x11, x2, x2
	add x12, x3, x3
	add x13, x4, x4
	add x14, x5, x5
	add x15, x6, x6
	add x19, x7, x7
	add x20, x8, x8
	add x21, x9, x9
	mul x22, x11, x21
	umulh x23, x11, x21
	mul x24, x12, x20
	umulh x17, x12, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x19
	umulh x17, x13, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x15
	umulh x17, x14, x15
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x1, x1
	umulh x17, x1, x1
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #864]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	mul x22, x10, x2
	umulh x23, x10, x2
	mul x24, x12, x21
	umulh x17, x12, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x20
	umulh x17, x13, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x19
	umulh x17, x14, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x6
	umulh x17, x15, x6
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #872]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	mul x22, x10, x3
	umulh x23, x10, x3
	mul x24, x13, x21
	umulh x17, x13, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x20
	umulh x17, x14, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x19
	umulh x17, x15, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x2, x2
	umulh x17, x2, x2
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #880]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	mul x22, x10, x4
	umulh x23, x10, x4
	mul x24, x11, x3
	umulh x17, x11, x3
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x21
	umulh x17, x14, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x20
	umulh x17, x15, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x7
	umulh x17, x19, x7
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #888]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	mul x22, x10, x5
	umulh x23, x10, x5
	mul x24, x11, x4
	umulh x17, x11, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x21
	umulh x17, x15, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x20
	umulh x17, x19, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x3, x3
	umulh x17, x3, x3
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #896]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	mul x22, x10, x6
	umulh x23, x10, x6
	mul x24, x11, x5
	umulh x17, x11, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x4
	umulh x17, x12, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x21
	umulh x17, x19, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x8
	umulh x17, x20, x8
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #904]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	mul x22, x10, x7
	umulh x23, x10, x7
	mul x24, x11, x6
	umulh x17, x11, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x5
	umulh x17, x12, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x21
	umulh x17, x20, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x4, x4
	umulh x17, x4, x4
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #912]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	mul x22, x10, x8
	umulh x23, x10, x8
	mul x24, x11, x7
	umulh x17, x11, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x6
	umulh x17, x12, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x5
	umulh x17, x13, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x21, x9
	umulh x17, x21, x9
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #920]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	mul x22, x10, x9
	umulh x23, x10, x9
	mul x24, x11, x8
	umulh x17, x11, x8
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x7
	umulh x17, x12, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x6
	umulh x17, x13, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x5, x5
	umulh x17, x5, x5
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #928]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #360
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #296]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #304]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #312]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #320]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #328]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #336]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #344]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #352]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #1
	add x1, x1, x16
	lsl x16, x2, #1
	add x2, x2, x16
	lsl x16, x3, #1
	add x3, x3, x16
	lsl x16, x4, #1
	add x4, x4, x16
	lsl x16, x5, #1
	add x5, x5, x16
	lsl x16, x6, #1
	add x6, x6, x16
	lsl x16, x7, #1
	add x7, x7, x16
	lsl x16, x8, #1
	add x8, x8, x16
	lsl x16, x9, #1
	add x9, x9, x16
	add x27, x0, #360
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #864]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #872]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #880]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #888]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #896]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #904]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #912]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #920]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #928]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	umov x30, v31.d[0]
	ldr x16, [sp, #224]
	subs x16, x16, #1
	str x16, [sp, #224]
	b.ne 1b
	ldp q8, q9, [sp, #0]
	ldp q10, q11, [sp, #32]
	ldp q12, q13, [sp, #64]
	ldp q14, q15, [sp, #96]
	ldp x19, x20, [sp, #128]
	ldp x21, x22, [sp, #144]
	ldp x23, x24, [sp, #160]
	ldp x25, x26, [sp, #176]
	ldp x27, x28, [sp, #192]
	ldp x29, x30, [sp, #208]
	add sp, sp, #256
	ret
