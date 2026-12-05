//! A prototype that only measures speed (the `benchmarking` skill). Unproven
//! code, written by a script; never merged.

use criterion::Criterion;

pub const USES: &[&str] = &["ecdh_p521"];

#[cfg(target_arch = "aarch64")]
core::arch::global_asm!(
    r#"
.p2align 4
.global protoq_calib
protoq_calib:
	sub sp, sp, #192
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	stp d8, d9, [sp, #112]
	stp d10, d11, [sp, #128]
	stp d12, d13, [sp, #144]
	stp d14, d15, [sp, #160]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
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
	ldr x16, [sp, #96]
	subs x16, x16, #1
	str x16, [sp, #96]
	b.ne 1b
	ldp x19, x20, [sp, #0]
	ldp x21, x22, [sp, #16]
	ldp x23, x24, [sp, #32]
	ldp x25, x26, [sp, #48]
	ldp x27, x28, [sp, #64]
	ldp x29, x30, [sp, #80]
	ldp d8, d9, [sp, #112]
	ldp d10, d11, [sp, #128]
	ldp d12, d13, [sp, #144]
	ldp d14, d15, [sp, #160]
	add sp, sp, #192
	ret
.p2align 4
.global protoq_adc
protoq_adc:
	sub sp, sp, #192
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	stp d8, d9, [sp, #112]
	stp d10, d11, [sp, #128]
	stp d12, d13, [sp, #144]
	stp d14, d15, [sp, #160]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	adc x1, x9, x10
	adc x2, x9, x10
	adc x3, x9, x10
	adc x4, x9, x10
	adc x5, x9, x10
	adc x6, x9, x10
	adc x7, x9, x10
	adc x8, x9, x10
	ldr x16, [sp, #96]
	subs x16, x16, #1
	str x16, [sp, #96]
	b.ne 1b
	ldp x19, x20, [sp, #0]
	ldp x21, x22, [sp, #16]
	ldp x23, x24, [sp, #32]
	ldp x25, x26, [sp, #48]
	ldp x27, x28, [sp, #64]
	ldp x29, x30, [sp, #80]
	ldp d8, d9, [sp, #112]
	ldp d10, d11, [sp, #128]
	ldp d12, d13, [sp, #144]
	ldp d14, d15, [sp, #160]
	add sp, sp, #192
	ret
.p2align 4
.global protoq_adcs
protoq_adcs:
	sub sp, sp, #192
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	stp d8, d9, [sp, #112]
	stp d10, d11, [sp, #128]
	stp d12, d13, [sp, #144]
	stp d14, d15, [sp, #160]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	adcs x1, x9, x10
	adcs x2, x9, x10
	adcs x3, x9, x10
	adcs x4, x9, x10
	adcs x5, x9, x10
	adcs x6, x9, x10
	adcs x7, x9, x10
	adcs x8, x9, x10
	ldr x16, [sp, #96]
	subs x16, x16, #1
	str x16, [sp, #96]
	b.ne 1b
	ldp x19, x20, [sp, #0]
	ldp x21, x22, [sp, #16]
	ldp x23, x24, [sp, #32]
	ldp x25, x26, [sp, #48]
	ldp x27, x28, [sp, #64]
	ldp x29, x30, [sp, #80]
	ldp d8, d9, [sp, #112]
	ldp d10, d11, [sp, #128]
	ldp d12, d13, [sp, #144]
	ldp d14, d15, [sp, #160]
	add sp, sp, #192
	ret
.p2align 4
.global protoq_adds
protoq_adds:
	sub sp, sp, #192
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	stp d8, d9, [sp, #112]
	stp d10, d11, [sp, #128]
	stp d12, d13, [sp, #144]
	stp d14, d15, [sp, #160]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	adds x1, x9, x10
	adds x2, x9, x10
	adds x3, x9, x10
	adds x4, x9, x10
	adds x5, x9, x10
	adds x6, x9, x10
	adds x7, x9, x10
	adds x8, x9, x10
	ldr x16, [sp, #96]
	subs x16, x16, #1
	str x16, [sp, #96]
	b.ne 1b
	ldp x19, x20, [sp, #0]
	ldp x21, x22, [sp, #16]
	ldp x23, x24, [sp, #32]
	ldp x25, x26, [sp, #48]
	ldp x27, x28, [sp, #64]
	ldp x29, x30, [sp, #80]
	ldp d8, d9, [sp, #112]
	ldp d10, d11, [sp, #128]
	ldp d12, d13, [sp, #144]
	ldp d14, d15, [sp, #160]
	add sp, sp, #192
	ret
.p2align 4
.global protoq_csel
protoq_csel:
	sub sp, sp, #192
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	stp d8, d9, [sp, #112]
	stp d10, d11, [sp, #128]
	stp d12, d13, [sp, #144]
	stp d14, d15, [sp, #160]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	csel x1, x9, x10, cc
	csel x2, x9, x10, cc
	csel x3, x9, x10, cc
	csel x4, x9, x10, cc
	csel x5, x9, x10, cc
	csel x6, x9, x10, cc
	csel x7, x9, x10, cc
	csel x8, x9, x10, cc
	ldr x16, [sp, #96]
	subs x16, x16, #1
	str x16, [sp, #96]
	b.ne 1b
	ldp x19, x20, [sp, #0]
	ldp x21, x22, [sp, #16]
	ldp x23, x24, [sp, #32]
	ldp x25, x26, [sp, #48]
	ldp x27, x28, [sp, #64]
	ldp x29, x30, [sp, #80]
	ldp d8, d9, [sp, #112]
	ldp d10, d11, [sp, #128]
	ldp d12, d13, [sp, #144]
	ldp d14, d15, [sp, #160]
	add sp, sp, #192
	ret
.p2align 4
.global protoq_adc_mul
protoq_adc_mul:
	sub sp, sp, #192
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	stp d8, d9, [sp, #112]
	stp d10, d11, [sp, #128]
	stp d12, d13, [sp, #144]
	stp d14, d15, [sp, #160]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	adc x5, x9, x10
	mul x23, x11, x12
	adc x6, x9, x10
	mul x24, x11, x12
	adc x7, x9, x10
	mul x25, x11, x12
	adc x8, x9, x10
	mul x26, x11, x12
	adc x1, x9, x10
	mul x19, x11, x12
	adc x2, x9, x10
	mul x20, x11, x12
	adc x3, x9, x10
	mul x21, x11, x12
	adc x4, x9, x10
	mul x22, x11, x12
	ldr x16, [sp, #96]
	subs x16, x16, #1
	str x16, [sp, #96]
	b.ne 1b
	ldp x19, x20, [sp, #0]
	ldp x21, x22, [sp, #16]
	ldp x23, x24, [sp, #32]
	ldp x25, x26, [sp, #48]
	ldp x27, x28, [sp, #64]
	ldp x29, x30, [sp, #80]
	ldp d8, d9, [sp, #112]
	ldp d10, d11, [sp, #128]
	ldp d12, d13, [sp, #144]
	ldp d14, d15, [sp, #160]
	add sp, sp, #192
	ret
.p2align 4
.global protoq_adds_mul
protoq_adds_mul:
	sub sp, sp, #192
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	stp d8, d9, [sp, #112]
	stp d10, d11, [sp, #128]
	stp d12, d13, [sp, #144]
	stp d14, d15, [sp, #160]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	adds x5, x9, x10
	mul x23, x11, x12
	adds x6, x9, x10
	mul x24, x11, x12
	adds x7, x9, x10
	mul x25, x11, x12
	adds x8, x9, x10
	mul x26, x11, x12
	adds x1, x9, x10
	mul x19, x11, x12
	adds x2, x9, x10
	mul x20, x11, x12
	adds x3, x9, x10
	mul x21, x11, x12
	adds x4, x9, x10
	mul x22, x11, x12
	ldr x16, [sp, #96]
	subs x16, x16, #1
	str x16, [sp, #96]
	b.ne 1b
	ldp x19, x20, [sp, #0]
	ldp x21, x22, [sp, #16]
	ldp x23, x24, [sp, #32]
	ldp x25, x26, [sp, #48]
	ldp x27, x28, [sp, #64]
	ldp x29, x30, [sp, #80]
	ldp d8, d9, [sp, #112]
	ldp d10, d11, [sp, #128]
	ldp d12, d13, [sp, #144]
	ldp d14, d15, [sp, #160]
	add sp, sp, #192
	ret
.p2align 4
.global protoq_adcs_mul
protoq_adcs_mul:
	sub sp, sp, #192
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	stp d8, d9, [sp, #112]
	stp d10, d11, [sp, #128]
	stp d12, d13, [sp, #144]
	stp d14, d15, [sp, #160]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	adcs x5, x9, x10
	mul x23, x11, x12
	adcs x6, x9, x10
	mul x24, x11, x12
	adcs x7, x9, x10
	mul x25, x11, x12
	adcs x8, x9, x10
	mul x26, x11, x12
	adcs x1, x9, x10
	mul x19, x11, x12
	adcs x2, x9, x10
	mul x20, x11, x12
	adcs x3, x9, x10
	mul x21, x11, x12
	adcs x4, x9, x10
	mul x22, x11, x12
	ldr x16, [sp, #96]
	subs x16, x16, #1
	str x16, [sp, #96]
	b.ne 1b
	ldp x19, x20, [sp, #0]
	ldp x21, x22, [sp, #16]
	ldp x23, x24, [sp, #32]
	ldp x25, x26, [sp, #48]
	ldp x27, x28, [sp, #64]
	ldp x29, x30, [sp, #80]
	ldp d8, d9, [sp, #112]
	ldp d10, d11, [sp, #128]
	ldp d12, d13, [sp, #144]
	ldp d14, d15, [sp, #160]
	add sp, sp, #192
	ret
.p2align 4
.global protoq_extr_add
protoq_extr_add:
	sub sp, sp, #192
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	stp d8, d9, [sp, #112]
	stp d10, d11, [sp, #128]
	stp d12, d13, [sp, #144]
	stp d14, d15, [sp, #160]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	extr x5, x9, x10, #58
	add x23, x11, x12
	extr x6, x9, x10, #58
	add x24, x11, x12
	extr x7, x9, x10, #58
	add x25, x11, x12
	extr x8, x9, x10, #58
	add x26, x11, x12
	extr x1, x9, x10, #58
	add x19, x11, x12
	extr x2, x9, x10, #58
	add x20, x11, x12
	extr x3, x9, x10, #58
	add x21, x11, x12
	extr x4, x9, x10, #58
	add x22, x11, x12
	ldr x16, [sp, #96]
	subs x16, x16, #1
	str x16, [sp, #96]
	b.ne 1b
	ldp x19, x20, [sp, #0]
	ldp x21, x22, [sp, #16]
	ldp x23, x24, [sp, #32]
	ldp x25, x26, [sp, #48]
	ldp x27, x28, [sp, #64]
	ldp x29, x30, [sp, #80]
	ldp d8, d9, [sp, #112]
	ldp d10, d11, [sp, #128]
	ldp d12, d13, [sp, #144]
	ldp d14, d15, [sp, #160]
	add sp, sp, #192
	ret
.p2align 4
.global protoq_extr_mul
protoq_extr_mul:
	sub sp, sp, #192
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	stp d8, d9, [sp, #112]
	stp d10, d11, [sp, #128]
	stp d12, d13, [sp, #144]
	stp d14, d15, [sp, #160]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	extr x5, x9, x10, #58
	mul x23, x11, x12
	extr x6, x9, x10, #58
	mul x24, x11, x12
	extr x7, x9, x10, #58
	mul x25, x11, x12
	extr x8, x9, x10, #58
	mul x26, x11, x12
	extr x1, x9, x10, #58
	mul x19, x11, x12
	extr x2, x9, x10, #58
	mul x20, x11, x12
	extr x3, x9, x10, #58
	mul x21, x11, x12
	extr x4, x9, x10, #58
	mul x22, x11, x12
	ldr x16, [sp, #96]
	subs x16, x16, #1
	str x16, [sp, #96]
	b.ne 1b
	ldp x19, x20, [sp, #0]
	ldp x21, x22, [sp, #16]
	ldp x23, x24, [sp, #32]
	ldp x25, x26, [sp, #48]
	ldp x27, x28, [sp, #64]
	ldp x29, x30, [sp, #80]
	ldp d8, d9, [sp, #112]
	ldp d10, d11, [sp, #128]
	ldp d12, d13, [sp, #144]
	ldp d14, d15, [sp, #160]
	add sp, sp, #192
	ret
.p2align 4
.global protoq_lsr_mul
protoq_lsr_mul:
	sub sp, sp, #192
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	stp d8, d9, [sp, #112]
	stp d10, d11, [sp, #128]
	stp d12, d13, [sp, #144]
	stp d14, d15, [sp, #160]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	lsr x5, x9, #58
	mul x23, x11, x12
	lsr x6, x9, #58
	mul x24, x11, x12
	lsr x7, x9, #58
	mul x25, x11, x12
	lsr x8, x9, #58
	mul x26, x11, x12
	lsr x1, x9, #58
	mul x19, x11, x12
	lsr x2, x9, #58
	mul x20, x11, x12
	lsr x3, x9, #58
	mul x21, x11, x12
	lsr x4, x9, #58
	mul x22, x11, x12
	ldr x16, [sp, #96]
	subs x16, x16, #1
	str x16, [sp, #96]
	b.ne 1b
	ldp x19, x20, [sp, #0]
	ldp x21, x22, [sp, #16]
	ldp x23, x24, [sp, #32]
	ldp x25, x26, [sp, #48]
	ldp x27, x28, [sp, #64]
	ldp x29, x30, [sp, #80]
	ldp d8, d9, [sp, #112]
	ldp d10, d11, [sp, #128]
	ldp d12, d13, [sp, #144]
	ldp d14, d15, [sp, #160]
	add sp, sp, #192
	ret
.p2align 4
.global protoq_add_mul3
protoq_add_mul3:
	sub sp, sp, #192
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	str x1, [sp, #96]
	stp d8, d9, [sp, #112]
	stp d10, d11, [sp, #128]
	stp d12, d13, [sp, #144]
	stp d14, d15, [sp, #160]
	movn x28, #0
	lsr x28, x28, #6
	mov x2, #0
.p2align 4
1:
	mul x1, x11, x12
	add x19, x9, x10
	add x13, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x14, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x15, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x13, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x14, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x15, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x13, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x14, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x15, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x13, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x14, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x15, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x13, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x14, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x15, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x13, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x14, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x15, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x13, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x14, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x15, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x13, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x14, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x15, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x13, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x14, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x15, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x13, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x14, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x15, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x13, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x14, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x15, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x13, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x14, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x15, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x13, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x14, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x15, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x13, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x14, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x15, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x13, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x14, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x15, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x13, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x14, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x15, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x13, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x14, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x15, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x13, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x14, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x15, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x13, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x14, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x15, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x13, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x14, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x15, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x13, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x14, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x15, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x13, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x14, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x15, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x13, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x14, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x15, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x13, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x14, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x15, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x13, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x14, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x15, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x13, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x14, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x15, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x13, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x14, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x15, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x13, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x14, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x15, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x13, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x14, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x15, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x13, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x14, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x15, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x13, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x14, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x15, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x13, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x14, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x15, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x13, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x14, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x15, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x13, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x14, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x15, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x13, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x14, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x15, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x13, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x14, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x15, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x13, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x14, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x15, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x13, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x14, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x15, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x13, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x14, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x15, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x13, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x14, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x15, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x13, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x14, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x15, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x13, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x14, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x15, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x13, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x14, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x15, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x13, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x14, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x15, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x13, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x14, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x15, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x13, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x14, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x15, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x13, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x14, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x15, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x13, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x14, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x15, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x13, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x14, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x15, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x13, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x14, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x15, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x13, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x14, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x15, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x13, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x14, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x15, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x13, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x14, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x15, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x13, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x14, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x15, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x13, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x14, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x15, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x13, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x14, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x15, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x13, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x14, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x15, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x13, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x14, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x15, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x13, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x14, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x15, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x13, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x14, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x15, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x13, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x14, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x15, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x13, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x14, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x15, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x13, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x14, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x15, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x13, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x14, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x15, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x13, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x14, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x15, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x13, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x14, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x15, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x13, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x14, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x15, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x13, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x14, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x15, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x13, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x14, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x15, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x13, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x14, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x15, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x13, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x14, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x15, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x13, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x14, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x15, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x13, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x14, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x15, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x13, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x14, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x15, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x13, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x14, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x15, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x13, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x14, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x15, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x13, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x14, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x15, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x13, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x14, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x15, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x13, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x14, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x15, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x13, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x14, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x15, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x13, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x14, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x15, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x13, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x14, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x15, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x13, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x14, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x15, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x13, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x14, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x15, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x13, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x14, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x15, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x13, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x14, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x15, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x13, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x14, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x15, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x13, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x14, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x15, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x13, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x14, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x15, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x13, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x14, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x15, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x13, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x14, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x15, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x13, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x14, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x15, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x13, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x14, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x15, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x13, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x14, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x15, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x13, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x14, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x15, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x13, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x14, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x15, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x13, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x14, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x15, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x13, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x14, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x15, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x13, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x14, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x15, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x13, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x14, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x15, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x13, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x14, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x15, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x13, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x14, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x15, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x13, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x14, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x15, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x13, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x14, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x15, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x13, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x14, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x15, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x13, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x14, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x15, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x13, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x14, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x15, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x13, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x14, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x15, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x13, x9, x10
	mul x6, x11, x12
	add x24, x9, x10
	add x14, x9, x10
	mul x7, x11, x12
	add x25, x9, x10
	add x15, x9, x10
	mul x8, x11, x12
	add x26, x9, x10
	add x13, x9, x10
	mul x1, x11, x12
	add x19, x9, x10
	add x14, x9, x10
	mul x2, x11, x12
	add x20, x9, x10
	add x15, x9, x10
	mul x3, x11, x12
	add x21, x9, x10
	add x13, x9, x10
	mul x4, x11, x12
	add x22, x9, x10
	add x14, x9, x10
	mul x5, x11, x12
	add x23, x9, x10
	add x15, x9, x10
	ldr x16, [sp, #96]
	subs x16, x16, #1
	str x16, [sp, #96]
	b.ne 1b
	ldp x19, x20, [sp, #0]
	ldp x21, x22, [sp, #16]
	ldp x23, x24, [sp, #32]
	ldp x25, x26, [sp, #48]
	ldp x27, x28, [sp, #64]
	ldp x29, x30, [sp, #80]
	ldp d8, d9, [sp, #112]
	ldp d10, d11, [sp, #128]
	ldp d12, d13, [sp, #144]
	ldp d14, d15, [sp, #160]
	add sp, sp, #192
	ret
"#
);

#[cfg(target_arch = "aarch64")]
unsafe extern "C" {
    fn protoq_calib(buf: *mut u64, iters: u64);
    fn protoq_adc(buf: *mut u64, iters: u64);
    fn protoq_adcs(buf: *mut u64, iters: u64);
    fn protoq_adds(buf: *mut u64, iters: u64);
    fn protoq_csel(buf: *mut u64, iters: u64);
    fn protoq_adc_mul(buf: *mut u64, iters: u64);
    fn protoq_adds_mul(buf: *mut u64, iters: u64);
    fn protoq_adcs_mul(buf: *mut u64, iters: u64);
    fn protoq_extr_add(buf: *mut u64, iters: u64);
    fn protoq_extr_mul(buf: *mut u64, iters: u64);
    fn protoq_lsr_mul(buf: *mut u64, iters: u64);
    fn protoq_add_mul3(buf: *mut u64, iters: u64);
}

#[cfg(target_arch = "aarch64")]
pub fn bench(c: &mut Criterion) {
    let mut buf = vec![0u64; 1024];
    let mut s = 0x1234_5678_9abc_def0u64;
    for w in buf.iter_mut() {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        *w = (s >> 6) & 0x0fff_ffff_0fff_ffff;
    }
    let base = buf.clone();
    let ks: &[(&str, unsafe extern "C" fn(*mut u64, u64))] = &[
        ("calib", protoq_calib),
        ("adc", protoq_adc),
        ("adcs", protoq_adcs),
        ("adds", protoq_adds),
        ("csel", protoq_csel),
        ("adc_mul", protoq_adc_mul),
        ("adds_mul", protoq_adds_mul),
        ("adcs_mul", protoq_adcs_mul),
        ("extr_add", protoq_extr_add),
        ("extr_mul", protoq_extr_mul),
        ("lsr_mul", protoq_lsr_mul),
        ("add_mul3", protoq_add_mul3),
    ];
    for (n, f) in ks {
        let mut g = c.benchmark_group(format!("protoq_{n}"));
        g.bench_function(criterion::BenchmarkId::new(crate::VG, 64), |b| {
            b.iter(|| {
                buf.copy_from_slice(&base);
                unsafe { f(buf.as_mut_ptr(), 64) }
            })
        });
        g.finish();
    }
}

#[cfg(not(target_arch = "aarch64"))]
pub fn bench(_: &mut Criterion) {}
