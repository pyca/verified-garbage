//! A prototype that only measures speed (the `benchmarking` skill). Unproven
//! code, written by a script; never merged.

use criterion::Criterion;

pub const USES: &[&str] = &["ecdh_p384"];

#[cfg(target_arch = "x86_64")]
core::arch::global_asm!(
    r#"
.p2align 4
.global protox86a_calib
protox86a_calib:
	lea r10, [rdi+8192]
.p2align 4
2:
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	add rax, rcx
	dec rsi
	jnz 2b
	vzeroupper
	ret
.p2align 4
.global protox86a_m384
protox86a_m384:
	lea r10, [rdi+8192]
.p2align 4
2:
	vmovdqu ymm15, YMMWORD PTR [r10+32]
	vpaddq ymm0, ymm0, YMMWORD PTR [r10+64]
	vpaddq ymm1, ymm1, YMMWORD PTR [r10+96]
	vpaddq ymm2, ymm2, YMMWORD PTR [r10+128]
	vpaddq ymm3, ymm3, YMMWORD PTR [r10+96]
	vpaddq ymm4, ymm4, YMMWORD PTR [r10+96]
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
	vpand ymm13, ymm6, ymm15
	vpand ymm11, ymm12, ymm15
	vpsrlq ymm14, ymm5, 48
	vpaddq ymm10, ymm13, ymm14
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
	vpand ymm13, ymm3, ymm15
	vpand ymm7, ymm12, ymm15
	vpsrlq ymm14, ymm2, 48
	vpaddq ymm6, ymm13, ymm14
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
	vpsrlq ymm8, ymm8, 48
	vpsllq ymm9, ymm8, 32
	vmovdqu ymm10, YMMWORD PTR [rdi+992]
	vpaddq ymm10, ymm10, YMMWORD PTR [r10+64]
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
	vmovdqu ymm10, YMMWORD PTR [rdi+1056]
	vpaddq ymm10, ymm10, YMMWORD PTR [r10+128]
	vpaddq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm8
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
	vpaddq ymm10, ymm10, YMMWORD PTR [r10+96]
	vpand ymm12, ymm10, ymm15
	vpsrlq ymm13, ymm10, 24
	vpand ymm13, ymm13, ymm15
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
	vpand ymm13, ymm13, ymm15
	vpaddq ymm12, ymm12, ymm11
	vmovdqu YMMWORD PTR [rdi+1120], ymm12
	vmovdqu YMMWORD PTR [rdi+1152], ymm13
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
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+704]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+672]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+640]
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
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+672]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+640]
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
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1056]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1024]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+992]
	vpaddq ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+3264], ymm8
	vpmuludq ymm8, ymm1, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1056]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1024]
	vpaddq ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+3968], ymm8
	vpmuludq ymm8, ymm2, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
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
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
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
	vpmuludq ymm8, ymm6, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+8032], ymm8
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
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1056]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1024]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+992]
	vpaddq ymm8, ymm8, ymm9
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm10, ymm10, ymm9
	vmovdqu YMMWORD PTR [rdi+1248], ymm10
	vpmuludq ymm8, ymm1, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1056]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1024]
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm2, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1056]
	vpaddq ymm8, ymm8, ymm9
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm10, ymm10, ymm9
	vmovdqu YMMWORD PTR [rdi+1280], ymm10
	vpmuludq ymm8, ymm3, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm4, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm10, ymm10, ymm9
	vmovdqu YMMWORD PTR [rdi+1312], ymm10
	vpmuludq ymm8, ymm5, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm6, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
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
	vpaddq ymm0, ymm9, YMMWORD PTR [rdi+8096]
	vmovdqa ymm10, ymm13
	vmovdqu ymm12, YMMWORD PTR [rdi+7968]
	vpsllq ymm9, ymm12, 32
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
	vmovdqu ymm12, YMMWORD PTR [rdi+1248]
	vpsllq ymm9, ymm12, 32
	vpand ymm9, ymm9, ymm15
	vpsrlq ymm8, ymm8, 16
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
	vpsllq ymm9, ymm12, 32
	vpand ymm9, ymm9, ymm15
	vpsrlq ymm8, ymm8, 16
	vpaddq ymm9, ymm9, ymm8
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
	vpand ymm9, ymm9, ymm15
	vpsrlq ymm8, ymm8, 16
	vpaddq ymm9, ymm9, ymm8
	vpaddq ymm13, ymm12, ymm9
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
	dec rsi
	jnz 2b
	vzeroupper
	ret
.p2align 4
.global protox86a_m384_core
protox86a_m384_core:
	lea r10, [rdi+8192]
.p2align 4
2:
	vpaddq ymm0, ymm0, YMMWORD PTR [r10+64]
	vpaddq ymm1, ymm1, YMMWORD PTR [r10+96]
	vpaddq ymm2, ymm2, YMMWORD PTR [r10+128]
	vpaddq ymm3, ymm3, YMMWORD PTR [r10+96]
	vpaddq ymm4, ymm4, YMMWORD PTR [r10+96]
	vpaddq ymm5, ymm5, YMMWORD PTR [r10+96]
	vpaddq ymm6, ymm6, YMMWORD PTR [r10+96]
	vpaddq ymm7, ymm7, YMMWORD PTR [r10+96]
	vpaddq ymm0, ymm0, ymm8
	vpaddq ymm2, ymm2, ymm8
	vpaddq ymm2, ymm2, ymm9
	vpaddq ymm10, ymm13, ymm14
	vpaddq ymm10, ymm13, ymm14
	vpaddq ymm10, ymm13, ymm14
	vpaddq ymm10, ymm13, ymm14
	vpaddq ymm6, ymm13, ymm14
	vpaddq ymm4, ymm13, ymm14
	vpaddq ymm2, ymm13, ymm14
	vpaddq ymm8, ymm8, YMMWORD PTR [r10+96]
	vpaddq ymm10, ymm10, YMMWORD PTR [r10+64]
	vpaddq ymm10, ymm10, ymm8
	vpaddq ymm11, ymm11, YMMWORD PTR [r10+96]
	vpaddq ymm12, ymm12, ymm10
	vpaddq ymm10, ymm10, YMMWORD PTR [r10+128]
	vpaddq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm8
	vpaddq ymm12, ymm12, ymm11
	vpaddq ymm11, ymm11, YMMWORD PTR [r10+96]
	vpaddq ymm12, ymm12, ymm10
	vpaddq ymm10, ymm10, YMMWORD PTR [r10+96]
	vpaddq ymm12, ymm12, ymm11
	vpaddq ymm11, ymm11, YMMWORD PTR [r10+96]
	vpaddq ymm12, ymm12, ymm10
	vpaddq ymm10, ymm10, YMMWORD PTR [r10+96]
	vpaddq ymm12, ymm12, ymm11
	vpaddq ymm12, ymm12, ymm10
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+640]
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+672]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+640]
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm10, ymm9
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+704]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+672]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+640]
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+832]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+704]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+672]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+640]
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm12, ymm10, ymm9
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+864]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+832]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+704]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+672]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+640]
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
	vpaddq ymm13, ymm10, ymm9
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
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1056]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1024]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+992]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm8, ymm1, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1056]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1024]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm8, ymm2, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1056]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm8, ymm3, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm8, ymm4, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm8, ymm5, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm8, ymm6, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm8, ymm7, YMMWORD PTR [rdi+1216]
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+640]
	vpaddq ymm8, ymm8, YMMWORD PTR [rdi+1504]
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+672]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+640]
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, YMMWORD PTR [rdi+1792]
	vpaddq ymm10, ymm10, ymm9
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
	vpaddq ymm10, ymm10, ymm9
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
	vpaddq ymm10, ymm10, ymm9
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
	vpaddq ymm10, ymm10, ymm9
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
	vpaddq ymm10, ymm10, ymm9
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
	vpaddq ymm10, ymm10, ymm9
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
	vpaddq ymm10, ymm10, ymm9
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
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1056]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1024]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+992]
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm10, ymm9
	vpmuludq ymm8, ymm1, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1056]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1024]
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm2, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1056]
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm10, ymm9
	vpmuludq ymm8, ymm3, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm4, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm10, ymm9
	vpmuludq ymm8, ymm5, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm6, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm10, ymm9
	vpmuludq ymm8, ymm7, YMMWORD PTR [rdi+1216]
	vpaddq ymm10, ymm8, ymm11
	vpaddq ymm13, ymm8, ymm9
	vpaddq ymm0, ymm9, YMMWORD PTR [rdi+8096]
	vpaddq ymm9, ymm9, ymm8
	vpaddq ymm13, ymm12, ymm9
	vpaddq ymm1, ymm9, YMMWORD PTR [rdi+1408]
	vpaddq ymm9, ymm9, ymm12
	vpaddq ymm13, ymm8, ymm9
	vpaddq ymm2, ymm9, YMMWORD PTR [rdi+1440]
	vpaddq ymm2, ymm2, ymm10
	vpaddq ymm9, ymm9, ymm8
	vpaddq ymm13, ymm12, ymm9
	vpaddq ymm3, ymm9, YMMWORD PTR [rdi+1472]
	vpaddq ymm3, ymm3, ymm11
	vpaddq ymm9, ymm9, ymm12
	vpaddq ymm13, ymm8, ymm9
	vpaddq ymm4, ymm9, YMMWORD PTR [rdi+1792]
	vpaddq ymm4, ymm4, ymm10
	vpaddq ymm9, ymm9, ymm8
	vpaddq ymm13, ymm12, ymm9
	vpaddq ymm5, ymm9, YMMWORD PTR [rdi+1856]
	vpaddq ymm5, ymm5, ymm11
	vpaddq ymm9, ymm9, ymm12
	vpaddq ymm13, ymm8, ymm9
	vpaddq ymm6, ymm9, YMMWORD PTR [rdi+2048]
	vpaddq ymm6, ymm6, ymm10
	vpaddq ymm9, ymm9, ymm8
	vpaddq ymm13, ymm12, ymm9
	vpaddq ymm7, ymm9, YMMWORD PTR [rdi+3264]
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm13, ymm10, YMMWORD PTR [r10+160]
	vpaddq ymm0, ymm0, ymm10
	vpaddq ymm2, ymm2, ymm10
	vpaddq ymm2, ymm2, ymm9
	vpaddq ymm9, ymm9, ymm13
	vpaddq ymm1, ymm1, ymm11
	vpaddq ymm3, ymm3, ymm11
	vpaddq ymm3, ymm3, ymm9
	vpaddq ymm9, ymm9, ymm13
	vpaddq ymm2, ymm2, ymm12
	vpaddq ymm4, ymm4, ymm12
	vpaddq ymm4, ymm4, ymm9
	vpaddq ymm5, ymm5, ymm13
	dec rsi
	jnz 2b
	vzeroupper
	ret
.p2align 4
.global protox86a_s384
protox86a_s384:
	lea r10, [rdi+8192]
.p2align 4
2:
	vmovdqu ymm15, YMMWORD PTR [r10+32]
	vpaddq ymm0, ymm0, YMMWORD PTR [r10+64]
	vpaddq ymm1, ymm1, YMMWORD PTR [r10+96]
	vpaddq ymm2, ymm2, YMMWORD PTR [r10+128]
	vpaddq ymm3, ymm3, YMMWORD PTR [r10+96]
	vpaddq ymm4, ymm4, YMMWORD PTR [r10+96]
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
	vpsllq ymm9, ymm10, 1
	vmovdqu YMMWORD PTR [rdi+1184], ymm9
	vmovdqu YMMWORD PTR [rdi+1472], ymm11
	vpsllq ymm9, ymm11, 1
	vmovdqu YMMWORD PTR [rdi+1216], ymm9
	vpsrlq ymm12, ymm6, 24
	vpand ymm13, ymm6, ymm15
	vpand ymm11, ymm12, ymm15
	vpsrlq ymm14, ymm5, 48
	vpaddq ymm10, ymm13, ymm14
	vmovdqu YMMWORD PTR [rdi+1376], ymm10
	vpsllq ymm9, ymm10, 1
	vmovdqu YMMWORD PTR [rdi+1120], ymm9
	vmovdqu YMMWORD PTR [rdi+1408], ymm11
	vpsllq ymm9, ymm11, 1
	vmovdqu YMMWORD PTR [rdi+1152], ymm9
	vpsrlq ymm12, ymm5, 24
	vpand ymm13, ymm5, ymm15
	vpand ymm11, ymm12, ymm15
	vpsrlq ymm14, ymm4, 48
	vpaddq ymm10, ymm13, ymm14
	vmovdqu YMMWORD PTR [rdi+1312], ymm10
	vpsllq ymm9, ymm10, 1
	vmovdqu YMMWORD PTR [rdi+1056], ymm9
	vmovdqu YMMWORD PTR [rdi+1344], ymm11
	vpsllq ymm9, ymm11, 1
	vmovdqu YMMWORD PTR [rdi+1088], ymm9
	vpsrlq ymm12, ymm4, 24
	vpand ymm13, ymm4, ymm15
	vpand ymm11, ymm12, ymm15
	vpsrlq ymm14, ymm3, 48
	vpaddq ymm10, ymm13, ymm14
	vmovdqu YMMWORD PTR [rdi+1248], ymm10
	vpsllq ymm9, ymm10, 1
	vmovdqu YMMWORD PTR [rdi+992], ymm9
	vmovdqu YMMWORD PTR [rdi+1280], ymm11
	vpsllq ymm9, ymm11, 1
	vmovdqu YMMWORD PTR [rdi+1024], ymm9
	vpsrlq ymm12, ymm3, 24
	vpand ymm13, ymm3, ymm15
	vpand ymm7, ymm12, ymm15
	vpsrlq ymm14, ymm2, 48
	vpaddq ymm6, ymm13, ymm14
	vpsllq ymm9, ymm6, 1
	vmovdqu YMMWORD PTR [rdi+928], ymm9
	vpsllq ymm9, ymm7, 1
	vmovdqu YMMWORD PTR [rdi+960], ymm9
	vpsrlq ymm12, ymm2, 24
	vpand ymm13, ymm2, ymm15
	vpand ymm5, ymm12, ymm15
	vpsrlq ymm14, ymm1, 48
	vpaddq ymm4, ymm13, ymm14
	vpsllq ymm9, ymm4, 1
	vmovdqu YMMWORD PTR [rdi+864], ymm9
	vpsllq ymm9, ymm5, 1
	vmovdqu YMMWORD PTR [rdi+896], ymm9
	vpsrlq ymm12, ymm1, 24
	vpand ymm13, ymm1, ymm15
	vpand ymm3, ymm12, ymm15
	vpsrlq ymm14, ymm0, 48
	vpaddq ymm2, ymm13, ymm14
	vpsllq ymm9, ymm2, 1
	vmovdqu YMMWORD PTR [rdi+704], ymm9
	vpsllq ymm9, ymm3, 1
	vmovdqu YMMWORD PTR [rdi+832], ymm9
	vpsrlq ymm12, ymm0, 24
	vpand ymm13, ymm0, ymm15
	vpand ymm1, ymm12, ymm15
	vmovdqa ymm0, ymm13
	vpsllq ymm9, ymm1, 1
	vmovdqu YMMWORD PTR [rdi+672], ymm9
	vpmuludq ymm8, ymm0, ymm0
	vmovdqa ymm10, ymm8
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+672]
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm10, ymm10, ymm9
	vmovdqu YMMWORD PTR [rdi+8096], ymm10
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+704]
	vpmuludq ymm9, ymm1, ymm1
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+832]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+704]
	vpaddq ymm8, ymm8, ymm9
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm12, ymm10, ymm9
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+864]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+832]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, ymm2
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+896]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+864]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+832]
	vpaddq ymm8, ymm8, ymm9
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm13, ymm10, ymm9
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+928]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+896]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+864]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, ymm3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+960]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+928]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+896]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+864]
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
	vpmuludq ymm9, ymm4, ymm4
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
	vpmuludq ymm9, ymm5, ymm5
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
	vpmuludq ymm9, ymm6, ymm6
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
	vpmuludq ymm9, ymm7, ymm7
	vpaddq ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+2080], ymm8
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1056]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1024]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+992]
	vpaddq ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+3264], ymm8
	vpmuludq ymm8, ymm1, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1056]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1024]
	vpaddq ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+3968], ymm8
	vpmuludq ymm8, ymm2, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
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
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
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
	vpmuludq ymm8, ymm6, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+8032], ymm8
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
	vmovdqu ymm8, YMMWORD PTR [rdi+1504]
	vpaddq ymm10, ymm8, ymm11
	vmovdqu ymm8, YMMWORD PTR [rdi+1792]
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm10, ymm10, ymm9
	vmovdqu YMMWORD PTR [rdi+1792], ymm10
	vmovdqu ymm8, YMMWORD PTR [rdi+1824]
	vpaddq ymm10, ymm8, ymm11
	vmovdqu ymm8, YMMWORD PTR [rdi+1856]
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm10, ymm10, ymm9
	vmovdqu YMMWORD PTR [rdi+1856], ymm10
	vmovdqu ymm8, YMMWORD PTR [rdi+1952]
	vpaddq ymm10, ymm8, ymm11
	vmovdqu ymm8, YMMWORD PTR [rdi+2048]
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm10, ymm10, ymm9
	vmovdqu YMMWORD PTR [rdi+2048], ymm10
	vmovdqu ymm8, YMMWORD PTR [rdi+2080]
	vpaddq ymm10, ymm8, ymm11
	vmovdqu ymm8, YMMWORD PTR [rdi+3264]
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm10, ymm10, ymm9
	vmovdqu YMMWORD PTR [rdi+3264], ymm10
	vpmuludq ymm8, ymm0, ymm0
	vpaddq ymm8, ymm8, YMMWORD PTR [rdi+3968]
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1024]
	vpaddq ymm8, ymm8, YMMWORD PTR [rdi+4000]
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm10, ymm10, ymm9
	vmovdqu YMMWORD PTR [rdi+4000], ymm10
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1056]
	vpmuludq ymm9, ymm1, ymm1
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, YMMWORD PTR [rdi+7936]
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1088]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1056]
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
	vpmuludq ymm9, ymm2, ymm2
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, YMMWORD PTR [rdi+8000]
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1152]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1088]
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
	vpmuludq ymm9, ymm3, ymm3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, YMMWORD PTR [rdi+8064]
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm10, ymm10, ymm9
	vmovdqu YMMWORD PTR [rdi+1248], ymm10
	vpmuludq ymm8, ymm1, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, ymm4
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm2, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm10, ymm10, ymm9
	vmovdqu YMMWORD PTR [rdi+1280], ymm10
	vpmuludq ymm8, ymm3, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, ymm5
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm4, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm10, ymm10, ymm9
	vmovdqu YMMWORD PTR [rdi+1312], ymm10
	vpmuludq ymm8, ymm5, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm6, ymm6
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm6, YMMWORD PTR [rdi+1216]
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm10, ymm10, ymm9
	vmovdqu YMMWORD PTR [rdi+1344], ymm10
	vpmuludq ymm8, ymm7, ymm7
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
	vpaddq ymm0, ymm9, YMMWORD PTR [rdi+8096]
	vmovdqa ymm10, ymm13
	vmovdqu ymm12, YMMWORD PTR [rdi+7968]
	vpsllq ymm9, ymm12, 32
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
	vmovdqu ymm12, YMMWORD PTR [rdi+1248]
	vpsllq ymm9, ymm12, 32
	vpand ymm9, ymm9, ymm15
	vpsrlq ymm8, ymm8, 16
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
	vpsllq ymm9, ymm12, 32
	vpand ymm9, ymm9, ymm15
	vpsrlq ymm8, ymm8, 16
	vpaddq ymm9, ymm9, ymm8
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
	vpand ymm9, ymm9, ymm15
	vpsrlq ymm8, ymm8, 16
	vpaddq ymm9, ymm9, ymm8
	vpaddq ymm13, ymm12, ymm9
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
	dec rsi
	jnz 2b
	vzeroupper
	ret
.p2align 4
.global protox86a_s384_core
protox86a_s384_core:
	lea r10, [rdi+8192]
.p2align 4
2:
	vpaddq ymm0, ymm0, YMMWORD PTR [r10+64]
	vpaddq ymm1, ymm1, YMMWORD PTR [r10+96]
	vpaddq ymm2, ymm2, YMMWORD PTR [r10+128]
	vpaddq ymm3, ymm3, YMMWORD PTR [r10+96]
	vpaddq ymm4, ymm4, YMMWORD PTR [r10+96]
	vpaddq ymm5, ymm5, YMMWORD PTR [r10+96]
	vpaddq ymm6, ymm6, YMMWORD PTR [r10+96]
	vpaddq ymm7, ymm7, YMMWORD PTR [r10+96]
	vpaddq ymm0, ymm0, ymm8
	vpaddq ymm2, ymm2, ymm8
	vpaddq ymm2, ymm2, ymm9
	vpaddq ymm10, ymm13, ymm14
	vpaddq ymm10, ymm13, ymm14
	vpaddq ymm10, ymm13, ymm14
	vpaddq ymm10, ymm13, ymm14
	vpaddq ymm6, ymm13, ymm14
	vpaddq ymm4, ymm13, ymm14
	vpaddq ymm2, ymm13, ymm14
	vpmuludq ymm8, ymm0, ymm0
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+672]
	vpaddq ymm10, ymm10, ymm9
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+704]
	vpmuludq ymm9, ymm1, ymm1
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+832]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+704]
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm12, ymm10, ymm9
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+864]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+832]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, ymm2
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+896]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+864]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+832]
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm13, ymm10, ymm9
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+928]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+896]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+864]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, ymm3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+960]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+928]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+896]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+864]
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm14, ymm10, ymm9
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+992]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+960]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+928]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+896]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, ymm4
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1024]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+992]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+960]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+928]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+896]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1056]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1024]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+992]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+960]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+928]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, ymm5
	vpaddq ymm8, ymm8, ymm9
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
	vpmuludq ymm9, ymm6, ymm6
	vpaddq ymm8, ymm8, ymm9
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
	vpmuludq ymm9, ymm7, ymm7
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1056]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1024]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+992]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm8, ymm1, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1056]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1024]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm8, ymm2, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1056]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm8, ymm3, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm8, ymm4, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm8, ymm5, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm8, ymm6, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm8, ymm7, YMMWORD PTR [rdi+1216]
	vpaddq ymm10, ymm8, ymm11
	vpaddq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpaddq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpaddq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpaddq ymm10, ymm10, ymm9
	vpmuludq ymm8, ymm0, ymm0
	vpaddq ymm8, ymm8, YMMWORD PTR [rdi+3968]
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1024]
	vpaddq ymm8, ymm8, YMMWORD PTR [rdi+4000]
	vpaddq ymm10, ymm10, ymm9
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1056]
	vpmuludq ymm9, ymm1, ymm1
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, YMMWORD PTR [rdi+7936]
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1088]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1056]
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, YMMWORD PTR [rdi+7968]
	vpaddq ymm10, ymm10, ymm9
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1120]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, ymm2
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, YMMWORD PTR [rdi+8000]
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1152]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, YMMWORD PTR [rdi+8032]
	vpaddq ymm10, ymm10, ymm9
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1184]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, ymm3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, YMMWORD PTR [rdi+8064]
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm10, ymm9
	vpmuludq ymm8, ymm1, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, ymm4
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm2, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm10, ymm9
	vpmuludq ymm8, ymm3, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, ymm5
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm4, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm10, ymm9
	vpmuludq ymm8, ymm5, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm6, ymm6
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm6, YMMWORD PTR [rdi+1216]
	vpaddq ymm10, ymm10, ymm9
	vpmuludq ymm8, ymm7, ymm7
	vpaddq ymm10, ymm8, ymm11
	vpaddq ymm13, ymm8, ymm9
	vpaddq ymm0, ymm9, YMMWORD PTR [rdi+8096]
	vpaddq ymm9, ymm9, ymm8
	vpaddq ymm13, ymm12, ymm9
	vpaddq ymm1, ymm9, YMMWORD PTR [rdi+1408]
	vpaddq ymm9, ymm9, ymm12
	vpaddq ymm13, ymm8, ymm9
	vpaddq ymm2, ymm9, YMMWORD PTR [rdi+1440]
	vpaddq ymm2, ymm2, ymm10
	vpaddq ymm9, ymm9, ymm8
	vpaddq ymm13, ymm12, ymm9
	vpaddq ymm3, ymm9, YMMWORD PTR [rdi+1472]
	vpaddq ymm3, ymm3, ymm11
	vpaddq ymm9, ymm9, ymm12
	vpaddq ymm13, ymm8, ymm9
	vpaddq ymm4, ymm9, YMMWORD PTR [rdi+1792]
	vpaddq ymm4, ymm4, ymm10
	vpaddq ymm9, ymm9, ymm8
	vpaddq ymm13, ymm12, ymm9
	vpaddq ymm5, ymm9, YMMWORD PTR [rdi+1856]
	vpaddq ymm5, ymm5, ymm11
	vpaddq ymm9, ymm9, ymm12
	vpaddq ymm13, ymm8, ymm9
	vpaddq ymm6, ymm9, YMMWORD PTR [rdi+2048]
	vpaddq ymm6, ymm6, ymm10
	vpaddq ymm9, ymm9, ymm8
	vpaddq ymm13, ymm12, ymm9
	vpaddq ymm7, ymm9, YMMWORD PTR [rdi+3264]
	vpaddq ymm7, ymm7, ymm11
	vpaddq ymm13, ymm10, YMMWORD PTR [r10+160]
	vpaddq ymm0, ymm0, ymm10
	vpaddq ymm2, ymm2, ymm10
	vpaddq ymm2, ymm2, ymm9
	vpaddq ymm9, ymm9, ymm13
	vpaddq ymm1, ymm1, ymm11
	vpaddq ymm3, ymm3, ymm11
	vpaddq ymm3, ymm3, ymm9
	vpaddq ymm9, ymm9, ymm13
	vpaddq ymm2, ymm2, ymm12
	vpaddq ymm4, ymm4, ymm12
	vpaddq ymm4, ymm4, ymm9
	vpaddq ymm5, ymm5, ymm13
	dec rsi
	jnz 2b
	vzeroupper
	ret
.p2align 4
.global protox86a_m521
protox86a_m521:
	lea r10, [rdi+8192]
.p2align 4
2:
	vmovdqu ymm15, YMMWORD PTR [r10]
	vmovdqu ymm9, YMMWORD PTR [rdi+5056]
	vpaddq ymm9, ymm9, YMMWORD PTR [r10+64]
	vpsrlq ymm13, ymm9, 58
	vpand ymm14, ymm9, ymm15
	vpsrlq ymm11, ymm9, 29
	vpand ymm11, ymm11, ymm15
	vmovdqu YMMWORD PTR [rdi+4512], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+5088]
	vpaddq ymm9, ymm9, YMMWORD PTR [r10+32]
	vpaddq ymm9, ymm9, ymm13
	vpsrlq ymm13, ymm9, 58
	vpand ymm10, ymm9, ymm15
	vpsrlq ymm11, ymm9, 29
	vpand ymm11, ymm11, ymm15
	vmovdqu YMMWORD PTR [rdi+4544], ymm10
	vmovdqu YMMWORD PTR [rdi+4576], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+5120]
	vpaddq ymm9, ymm9, YMMWORD PTR [r10+32]
	vpaddq ymm9, ymm9, ymm13
	vpsrlq ymm13, ymm9, 58
	vpand ymm10, ymm9, ymm15
	vpsrlq ymm11, ymm9, 29
	vpand ymm11, ymm11, ymm15
	vmovdqu YMMWORD PTR [rdi+4608], ymm10
	vmovdqu YMMWORD PTR [rdi+4640], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+5152]
	vpaddq ymm9, ymm9, YMMWORD PTR [r10+32]
	vpaddq ymm9, ymm9, ymm13
	vpsrlq ymm13, ymm9, 58
	vpand ymm10, ymm9, ymm15
	vpsrlq ymm11, ymm9, 29
	vpand ymm11, ymm11, ymm15
	vmovdqu YMMWORD PTR [rdi+4672], ymm10
	vmovdqu YMMWORD PTR [rdi+4704], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+5184]
	vpaddq ymm9, ymm9, YMMWORD PTR [r10+32]
	vpaddq ymm9, ymm9, ymm13
	vpsrlq ymm13, ymm9, 58
	vpand ymm10, ymm9, ymm15
	vpsrlq ymm11, ymm9, 29
	vpand ymm11, ymm11, ymm15
	vmovdqu YMMWORD PTR [rdi+4736], ymm10
	vmovdqu YMMWORD PTR [rdi+4768], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+5216]
	vpaddq ymm9, ymm9, YMMWORD PTR [r10+32]
	vpaddq ymm9, ymm9, ymm13
	vpsrlq ymm13, ymm9, 58
	vpand ymm10, ymm9, ymm15
	vpsrlq ymm11, ymm9, 29
	vpand ymm11, ymm11, ymm15
	vmovdqu YMMWORD PTR [rdi+4800], ymm10
	vmovdqu YMMWORD PTR [rdi+4832], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+5248]
	vpaddq ymm9, ymm9, YMMWORD PTR [r10+32]
	vpaddq ymm9, ymm9, ymm13
	vpsrlq ymm13, ymm9, 58
	vpand ymm10, ymm9, ymm15
	vpsrlq ymm11, ymm9, 29
	vpand ymm11, ymm11, ymm15
	vmovdqu YMMWORD PTR [rdi+4864], ymm10
	vmovdqu YMMWORD PTR [rdi+4896], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+5280]
	vpaddq ymm9, ymm9, YMMWORD PTR [r10+32]
	vpaddq ymm9, ymm9, ymm13
	vpsrlq ymm13, ymm9, 58
	vpand ymm10, ymm9, ymm15
	vpsrlq ymm11, ymm9, 29
	vpand ymm11, ymm11, ymm15
	vmovdqu YMMWORD PTR [rdi+4928], ymm10
	vmovdqu YMMWORD PTR [rdi+4960], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+5312]
	vpaddq ymm9, ymm9, YMMWORD PTR [r10+32]
	vpaddq ymm9, ymm9, ymm13
	vpsrlq ymm13, ymm9, 57
	vpand ymm10, ymm9, ymm15
	vpsrlq ymm11, ymm9, 29
	vmovdqu ymm9, YMMWORD PTR [r10+128]
	vpand ymm11, ymm11, ymm9
	vmovdqu YMMWORD PTR [rdi+4992], ymm10
	vmovdqu YMMWORD PTR [rdi+5024], ymm11
	vpaddq ymm14, ymm14, ymm13
	vmovdqu YMMWORD PTR [rdi+4480], ymm14
	vpaddq ymm0, ymm0, YMMWORD PTR [r10+64]
	vpsrlq ymm13, ymm0, 58
	vpand ymm14, ymm0, ymm15
	vpsrlq ymm10, ymm0, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+5664], ymm10
	vpaddq ymm1, ymm1, YMMWORD PTR [r10+32]
	vpaddq ymm1, ymm1, ymm13
	vpsrlq ymm13, ymm1, 58
	vpand ymm9, ymm1, ymm15
	vpsrlq ymm10, ymm1, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+5696], ymm9
	vmovdqu YMMWORD PTR [rdi+5728], ymm10
	vpaddq ymm2, ymm2, YMMWORD PTR [r10+32]
	vpaddq ymm2, ymm2, ymm13
	vpsrlq ymm13, ymm2, 58
	vpand ymm9, ymm2, ymm15
	vpsrlq ymm10, ymm2, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu YMMWORD PTR [rdi+5088], ymm10
	vpaddq ymm3, ymm3, YMMWORD PTR [r10+32]
	vpaddq ymm3, ymm3, ymm13
	vpsrlq ymm13, ymm3, 58
	vpand ymm9, ymm3, ymm15
	vpsrlq ymm10, ymm3, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu YMMWORD PTR [rdi+5152], ymm10
	vpaddq ymm4, ymm4, YMMWORD PTR [r10+32]
	vpaddq ymm4, ymm4, ymm13
	vpsrlq ymm13, ymm4, 58
	vpand ymm9, ymm4, ymm15
	vpsrlq ymm10, ymm4, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu YMMWORD PTR [rdi+5216], ymm10
	vpaddq ymm5, ymm5, YMMWORD PTR [r10+32]
	vpaddq ymm5, ymm5, ymm13
	vpsrlq ymm13, ymm5, 58
	vpand ymm9, ymm5, ymm15
	vpsrlq ymm10, ymm5, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu YMMWORD PTR [rdi+5280], ymm10
	vpaddq ymm6, ymm6, YMMWORD PTR [r10+32]
	vpaddq ymm6, ymm6, ymm13
	vpsrlq ymm13, ymm6, 58
	vpand ymm9, ymm6, ymm15
	vpsrlq ymm10, ymm6, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	vmovdqu YMMWORD PTR [rdi+5344], ymm10
	vpaddq ymm7, ymm7, YMMWORD PTR [r10+32]
	vpaddq ymm7, ymm7, ymm13
	vpsrlq ymm13, ymm7, 58
	vpand ymm9, ymm7, ymm15
	vpsrlq ymm10, ymm7, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+5376], ymm9
	vmovdqu YMMWORD PTR [rdi+5408], ymm10
	vpaddq ymm8, ymm8, YMMWORD PTR [r10+32]
	vpaddq ymm8, ymm8, ymm13
	vpsrlq ymm13, ymm8, 57
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm10, ymm8, 29
	vmovdqu ymm8, YMMWORD PTR [r10+128]
	vpand ymm10, ymm10, ymm8
	vmovdqu YMMWORD PTR [rdi+5440], ymm9
	vmovdqu YMMWORD PTR [rdi+5472], ymm10
	vpaddq ymm14, ymm14, ymm13
	vmovdqu YMMWORD PTR [rdi+5632], ymm14
	vmovdqu ymm0, YMMWORD PTR [rdi+5056]
	vmovdqu ymm1, YMMWORD PTR [rdi+5088]
	vmovdqu ymm2, YMMWORD PTR [rdi+5120]
	vmovdqu ymm3, YMMWORD PTR [rdi+5152]
	vmovdqu ymm4, YMMWORD PTR [rdi+5184]
	vmovdqu ymm5, YMMWORD PTR [rdi+5216]
	vmovdqu ymm6, YMMWORD PTR [rdi+5248]
	vmovdqu ymm7, YMMWORD PTR [rdi+5280]
	vmovdqu ymm8, YMMWORD PTR [rdi+5312]
	vmovdqu ymm9, YMMWORD PTR [rdi+5344]
	vmovdqu ymm10, YMMWORD PTR [rdi+5376]
	vmovdqu ymm11, YMMWORD PTR [rdi+5408]
	vmovdqu ymm12, YMMWORD PTR [rdi+5440]
	vmovdqu ymm13, YMMWORD PTR [rdi+5472]
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4928]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vmovdqu YMMWORD PTR [rdi+5056], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4960]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vmovdqu YMMWORD PTR [rdi+5088], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4992]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vmovdqu YMMWORD PTR [rdi+5120], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vmovdqu YMMWORD PTR [rdi+5152], ymm14
	vpmuludq ymm14, ymm1, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5184], ymm14
	vpmuludq ymm14, ymm2, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5216], ymm14
	vpmuludq ymm14, ymm3, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5248], ymm14
	vpmuludq ymm14, ymm4, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5280], ymm14
	vpmuludq ymm14, ymm5, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5312], ymm14
	vpmuludq ymm14, ymm6, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5344], ymm14
	vpmuludq ymm14, ymm7, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5376], ymm14
	vpmuludq ymm14, ymm8, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5408], ymm14
	vpmuludq ymm14, ymm9, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5440], ymm14
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5472], ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5504], ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5536], ymm14
	vpmuludq ymm14, ymm13, YMMWORD PTR [rdi+5024]
	vpsllq ymm14, ymm14, 1
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5568], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4896]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5600], ymm14
	vmovdqu ymm9, YMMWORD PTR [rdi+5632]
	vmovdqu ymm10, YMMWORD PTR [rdi+5664]
	vmovdqu ymm11, YMMWORD PTR [rdi+5696]
	vmovdqu ymm12, YMMWORD PTR [rdi+5728]
	vmovdqu ymm8, YMMWORD PTR [r10]
	vpmuludq ymm13, ymm10, YMMWORD PTR [rdi+5024]
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4992]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4960]
	vpaddq ymm13, ymm13, ymm14
	vpsllq ymm13, ymm13, 1
	vpmuludq ymm14, ymm9, YMMWORD PTR [rdi+4480]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5056]
	vpsrlq ymm15, ymm13, 29
	vpand ymm0, ymm13, ymm8
	vpmuludq ymm13, ymm11, YMMWORD PTR [rdi+5024]
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4992]
	vpaddq ymm13, ymm13, ymm14
	vpsllq ymm13, ymm13, 1
	vpmuludq ymm14, ymm9, YMMWORD PTR [rdi+4512]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4480]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5088]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm13, ymm13, ymm8
	vpsllq ymm13, ymm13, 29
	vpaddq ymm0, ymm0, ymm13
	vpmuludq ymm13, ymm12, YMMWORD PTR [rdi+5024]
	vpsllq ymm13, ymm13, 1
	vpmuludq ymm14, ymm9, YMMWORD PTR [rdi+4544]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4512]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4480]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5120]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm1, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4576]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4544]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4512]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4480]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5152]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm13, ymm13, ymm8
	vpsllq ymm13, ymm13, 29
	vpaddq ymm1, ymm1, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4608]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4576]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4544]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4512]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5184]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm2, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4640]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4608]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4576]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4544]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5216]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm13, ymm13, ymm8
	vpsllq ymm13, ymm13, 29
	vpaddq ymm2, ymm2, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4672]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4640]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4608]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4576]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5248]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm3, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4704]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4672]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4640]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4608]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5280]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm13, ymm13, ymm8
	vpsllq ymm13, ymm13, 29
	vpaddq ymm3, ymm3, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4736]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4704]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4672]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4640]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5312]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm4, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4768]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4736]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4704]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4672]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5344]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm13, ymm13, ymm8
	vpsllq ymm13, ymm13, 29
	vpaddq ymm4, ymm4, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4800]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4768]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4736]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4704]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5376]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm5, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4832]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4800]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4768]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4736]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5408]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm13, ymm13, ymm8
	vpsllq ymm13, ymm13, 29
	vpaddq ymm5, ymm5, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4864]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4832]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4800]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4768]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5440]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm6, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4896]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4864]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4832]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4800]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5472]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm13, ymm13, ymm8
	vpsllq ymm13, ymm13, 29
	vpaddq ymm6, ymm6, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4928]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4896]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4864]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4832]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5504]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm7, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4960]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4928]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4896]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4864]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5536]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm13, ymm13, ymm8
	vpsllq ymm13, ymm13, 29
	vpaddq ymm7, ymm7, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4992]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4960]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4928]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4896]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5568]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm8, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+5024]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4992]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4960]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4928]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5600]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 28
	vmovdqu ymm14, YMMWORD PTR [r10+128]
	vpand ymm13, ymm13, ymm14
	vpsllq ymm13, ymm13, 29
	vpaddq ymm8, ymm8, ymm13
	vpaddq ymm0, ymm0, ymm15
	dec rsi
	jnz 2b
	vzeroupper
	ret
.p2align 4
.global protox86a_m521_core
protox86a_m521_core:
	lea r10, [rdi+8192]
.p2align 4
2:
	vpaddq ymm9, ymm9, YMMWORD PTR [r10+64]
	vpaddq ymm9, ymm9, YMMWORD PTR [r10+32]
	vpaddq ymm9, ymm9, ymm13
	vpaddq ymm9, ymm9, YMMWORD PTR [r10+32]
	vpaddq ymm9, ymm9, ymm13
	vpaddq ymm9, ymm9, YMMWORD PTR [r10+32]
	vpaddq ymm9, ymm9, ymm13
	vpaddq ymm9, ymm9, YMMWORD PTR [r10+32]
	vpaddq ymm9, ymm9, ymm13
	vpaddq ymm9, ymm9, YMMWORD PTR [r10+32]
	vpaddq ymm9, ymm9, ymm13
	vpaddq ymm9, ymm9, YMMWORD PTR [r10+32]
	vpaddq ymm9, ymm9, ymm13
	vpaddq ymm9, ymm9, YMMWORD PTR [r10+32]
	vpaddq ymm9, ymm9, ymm13
	vpaddq ymm9, ymm9, YMMWORD PTR [r10+32]
	vpaddq ymm9, ymm9, ymm13
	vpaddq ymm14, ymm14, ymm13
	vpaddq ymm0, ymm0, YMMWORD PTR [r10+64]
	vpaddq ymm1, ymm1, YMMWORD PTR [r10+32]
	vpaddq ymm1, ymm1, ymm13
	vpaddq ymm2, ymm2, YMMWORD PTR [r10+32]
	vpaddq ymm2, ymm2, ymm13
	vpaddq ymm3, ymm3, YMMWORD PTR [r10+32]
	vpaddq ymm3, ymm3, ymm13
	vpaddq ymm4, ymm4, YMMWORD PTR [r10+32]
	vpaddq ymm4, ymm4, ymm13
	vpaddq ymm5, ymm5, YMMWORD PTR [r10+32]
	vpaddq ymm5, ymm5, ymm13
	vpaddq ymm6, ymm6, YMMWORD PTR [r10+32]
	vpaddq ymm6, ymm6, ymm13
	vpaddq ymm7, ymm7, YMMWORD PTR [r10+32]
	vpaddq ymm7, ymm7, ymm13
	vpaddq ymm8, ymm8, YMMWORD PTR [r10+32]
	vpaddq ymm8, ymm8, ymm13
	vpaddq ymm14, ymm14, ymm13
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4928]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4960]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4992]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm1, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm2, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm3, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm4, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm5, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm6, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm7, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm8, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm9, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm13, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4896]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm13, ymm10, YMMWORD PTR [rdi+5024]
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4992]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4960]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm9, YMMWORD PTR [rdi+4480]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5056]
	vpmuludq ymm13, ymm11, YMMWORD PTR [rdi+5024]
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4992]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm9, YMMWORD PTR [rdi+4512]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4480]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5088]
	vpaddq ymm13, ymm13, ymm15
	vpaddq ymm0, ymm0, ymm13
	vpmuludq ymm13, ymm12, YMMWORD PTR [rdi+5024]
	vpmuludq ymm14, ymm9, YMMWORD PTR [rdi+4544]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4512]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4480]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5120]
	vpaddq ymm13, ymm13, ymm15
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4576]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4544]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4512]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4480]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5152]
	vpaddq ymm13, ymm13, ymm15
	vpaddq ymm1, ymm1, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4608]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4576]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4544]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4512]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5184]
	vpaddq ymm13, ymm13, ymm15
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4640]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4608]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4576]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4544]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5216]
	vpaddq ymm13, ymm13, ymm15
	vpaddq ymm2, ymm2, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4672]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4640]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4608]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4576]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5248]
	vpaddq ymm13, ymm13, ymm15
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4704]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4672]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4640]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4608]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5280]
	vpaddq ymm13, ymm13, ymm15
	vpaddq ymm3, ymm3, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4736]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4704]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4672]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4640]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5312]
	vpaddq ymm13, ymm13, ymm15
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4768]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4736]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4704]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4672]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5344]
	vpaddq ymm13, ymm13, ymm15
	vpaddq ymm4, ymm4, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4800]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4768]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4736]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4704]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5376]
	vpaddq ymm13, ymm13, ymm15
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4832]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4800]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4768]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4736]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5408]
	vpaddq ymm13, ymm13, ymm15
	vpaddq ymm5, ymm5, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4864]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4832]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4800]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4768]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5440]
	vpaddq ymm13, ymm13, ymm15
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4896]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4864]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4832]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4800]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5472]
	vpaddq ymm13, ymm13, ymm15
	vpaddq ymm6, ymm6, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4928]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4896]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4864]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4832]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5504]
	vpaddq ymm13, ymm13, ymm15
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4960]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4928]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4896]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4864]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5536]
	vpaddq ymm13, ymm13, ymm15
	vpaddq ymm7, ymm7, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4992]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4960]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4928]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4896]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5568]
	vpaddq ymm13, ymm13, ymm15
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+5024]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4992]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4960]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4928]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5600]
	vpaddq ymm13, ymm13, ymm15
	vpaddq ymm8, ymm8, ymm13
	vpaddq ymm0, ymm0, ymm15
	dec rsi
	jnz 2b
	vzeroupper
	ret
.p2align 4
.global protox86a_s521
protox86a_s521:
	lea r10, [rdi+8192]
.p2align 4
2:
	vmovdqu ymm15, YMMWORD PTR [r10]
	vpaddq ymm0, ymm0, YMMWORD PTR [r10+64]
	vpsrlq ymm13, ymm0, 58
	vpand ymm14, ymm0, ymm15
	vpsrlq ymm10, ymm0, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+4512], ymm10
	vpaddq ymm1, ymm1, YMMWORD PTR [r10+32]
	vpaddq ymm1, ymm1, ymm13
	vpsrlq ymm13, ymm1, 58
	vpand ymm9, ymm1, ymm15
	vpsrlq ymm10, ymm1, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+4544], ymm9
	vmovdqu YMMWORD PTR [rdi+4576], ymm10
	vpaddq ymm2, ymm2, YMMWORD PTR [r10+32]
	vpaddq ymm2, ymm2, ymm13
	vpsrlq ymm13, ymm2, 58
	vpand ymm9, ymm2, ymm15
	vpsrlq ymm10, ymm2, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+4608], ymm9
	vmovdqu YMMWORD PTR [rdi+4640], ymm10
	vpaddq ymm3, ymm3, YMMWORD PTR [r10+32]
	vpaddq ymm3, ymm3, ymm13
	vpsrlq ymm13, ymm3, 58
	vpand ymm9, ymm3, ymm15
	vpsrlq ymm10, ymm3, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+4672], ymm9
	vmovdqu YMMWORD PTR [rdi+4704], ymm10
	vpaddq ymm4, ymm4, YMMWORD PTR [r10+32]
	vpaddq ymm4, ymm4, ymm13
	vpsrlq ymm13, ymm4, 58
	vpand ymm9, ymm4, ymm15
	vpsrlq ymm10, ymm4, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+4736], ymm9
	vmovdqu YMMWORD PTR [rdi+4768], ymm10
	vpaddq ymm5, ymm5, YMMWORD PTR [r10+32]
	vpaddq ymm5, ymm5, ymm13
	vpsrlq ymm13, ymm5, 58
	vpand ymm9, ymm5, ymm15
	vpsrlq ymm10, ymm5, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+4800], ymm9
	vpsllq ymm11, ymm9, 1
	vmovdqu YMMWORD PTR [rdi+5056], ymm11
	vmovdqu YMMWORD PTR [rdi+4832], ymm10
	vpsllq ymm11, ymm10, 1
	vmovdqu YMMWORD PTR [rdi+5088], ymm11
	vpaddq ymm6, ymm6, YMMWORD PTR [r10+32]
	vpaddq ymm6, ymm6, ymm13
	vpsrlq ymm13, ymm6, 58
	vpand ymm9, ymm6, ymm15
	vpsrlq ymm10, ymm6, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+4864], ymm9
	vpsllq ymm11, ymm9, 1
	vmovdqu YMMWORD PTR [rdi+5120], ymm11
	vmovdqu YMMWORD PTR [rdi+4896], ymm10
	vpsllq ymm11, ymm10, 1
	vmovdqu YMMWORD PTR [rdi+5152], ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [r10+32]
	vpaddq ymm7, ymm7, ymm13
	vpsrlq ymm13, ymm7, 58
	vpand ymm9, ymm7, ymm15
	vpsrlq ymm10, ymm7, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+4928], ymm9
	vpsllq ymm11, ymm9, 1
	vmovdqu YMMWORD PTR [rdi+5184], ymm11
	vmovdqu YMMWORD PTR [rdi+4960], ymm10
	vpsllq ymm11, ymm10, 1
	vmovdqu YMMWORD PTR [rdi+5216], ymm11
	vpaddq ymm8, ymm8, YMMWORD PTR [r10+32]
	vpaddq ymm8, ymm8, ymm13
	vpsrlq ymm13, ymm8, 57
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm10, ymm8, 29
	vmovdqu ymm8, YMMWORD PTR [r10+128]
	vpand ymm10, ymm10, ymm8
	vmovdqu YMMWORD PTR [rdi+4992], ymm9
	vpsllq ymm11, ymm9, 1
	vmovdqu YMMWORD PTR [rdi+5248], ymm11
	vmovdqu YMMWORD PTR [rdi+5024], ymm10
	vpsllq ymm11, ymm10, 1
	vmovdqu YMMWORD PTR [rdi+5280], ymm11
	vpaddq ymm14, ymm14, ymm13
	vmovdqu YMMWORD PTR [rdi+4480], ymm14
	vmovdqu ymm0, YMMWORD PTR [rdi+4608]
	vpsllq ymm0, ymm0, 1
	vmovdqu ymm1, YMMWORD PTR [rdi+4640]
	vpsllq ymm1, ymm1, 1
	vmovdqu ymm2, YMMWORD PTR [rdi+4672]
	vpsllq ymm2, ymm2, 1
	vmovdqu ymm3, YMMWORD PTR [rdi+4704]
	vpsllq ymm3, ymm3, 1
	vmovdqu ymm4, YMMWORD PTR [rdi+4736]
	vpsllq ymm4, ymm4, 1
	vmovdqu ymm5, YMMWORD PTR [rdi+4768]
	vpsllq ymm5, ymm5, 1
	vmovdqu ymm6, YMMWORD PTR [rdi+4800]
	vpsllq ymm6, ymm6, 1
	vmovdqu ymm7, YMMWORD PTR [rdi+4832]
	vpsllq ymm7, ymm7, 1
	vmovdqu ymm8, YMMWORD PTR [rdi+4864]
	vpsllq ymm8, ymm8, 1
	vmovdqu ymm9, YMMWORD PTR [rdi+4896]
	vpsllq ymm9, ymm9, 1
	vmovdqu ymm10, YMMWORD PTR [rdi+4928]
	vpsllq ymm10, ymm10, 1
	vmovdqu ymm11, YMMWORD PTR [rdi+4960]
	vpsllq ymm11, ymm11, 1
	vmovdqu ymm12, YMMWORD PTR [rdi+4992]
	vpsllq ymm12, ymm12, 1
	vmovdqu ymm13, YMMWORD PTR [rdi+5024]
	vpsllq ymm13, ymm13, 1
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+5184]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+5152]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+5120]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+5088]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+5056]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5312], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+5216]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+5184]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+5152]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+5120]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+5088]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+5056]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5344], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+5248]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+5184]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+5152]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+5120]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+5088]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5376], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+5280]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+5184]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+5152]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+5120]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+5088]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5408], ymm14
	vpmuludq ymm14, ymm1, YMMWORD PTR [rdi+5280]
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+5184]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+5152]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+5120]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5440], ymm14
	vpmuludq ymm14, ymm2, YMMWORD PTR [rdi+5280]
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+5184]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+5152]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+5120]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5472], ymm14
	vpmuludq ymm14, ymm3, YMMWORD PTR [rdi+5280]
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+5184]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+5152]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5504], ymm14
	vpmuludq ymm14, ymm4, YMMWORD PTR [rdi+5280]
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+5184]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+5152]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5536], ymm14
	vmovdqu ymm14, YMMWORD PTR [rdi+4608]
	vpmuludq ymm14, ymm14, ymm14
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+5280]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+5184]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5568], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4640]
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+5280]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+5184]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5600], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4672]
	vmovdqu ymm15, YMMWORD PTR [rdi+4640]
	vpmuludq ymm15, ymm15, ymm15
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+5280]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5632], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4704]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+5280]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5664], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4736]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4672]
	vpmuludq ymm15, ymm15, ymm15
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+5280]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5696], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4768]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+5280]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5728], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4800]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4704]
	vpmuludq ymm15, ymm15, ymm15
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+5280]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5760], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4832]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+5280]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5792], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4864]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4736]
	vpmuludq ymm15, ymm15, ymm15
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+5024]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5824], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4896]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5856], ymm14
	vmovdqu ymm9, YMMWORD PTR [rdi+4480]
	vpsllq ymm9, ymm9, 1
	vmovdqu ymm10, YMMWORD PTR [rdi+4512]
	vpsllq ymm10, ymm10, 1
	vmovdqu ymm11, YMMWORD PTR [rdi+4544]
	vpsllq ymm11, ymm11, 1
	vmovdqu ymm12, YMMWORD PTR [rdi+4576]
	vpsllq ymm12, ymm12, 1
	vmovdqu ymm8, YMMWORD PTR [r10]
	vmovdqu ymm13, YMMWORD PTR [rdi+4480]
	vpmuludq ymm13, ymm13, ymm13
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+5280]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+5248]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+5216]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5312]
	vpsrlq ymm15, ymm13, 29
	vpand ymm0, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4512]
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+5280]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+5248]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5344]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm13, ymm13, ymm8
	vpsllq ymm13, ymm13, 29
	vpaddq ymm0, ymm0, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4544]
	vmovdqu ymm14, YMMWORD PTR [rdi+4512]
	vpmuludq ymm14, ymm14, ymm14
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+5280]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5376]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm1, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4576]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4544]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5408]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm13, ymm13, ymm8
	vpsllq ymm13, ymm13, 29
	vpaddq ymm1, ymm1, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4608]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4576]
	vpaddq ymm13, ymm13, ymm14
	vmovdqu ymm14, YMMWORD PTR [rdi+4544]
	vpmuludq ymm14, ymm14, ymm14
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5440]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm2, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4640]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4608]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4576]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5472]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm13, ymm13, ymm8
	vpsllq ymm13, ymm13, 29
	vpaddq ymm2, ymm2, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4672]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4640]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4608]
	vpaddq ymm13, ymm13, ymm14
	vmovdqu ymm14, YMMWORD PTR [rdi+4576]
	vpmuludq ymm14, ymm14, ymm14
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5504]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm3, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4704]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4672]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4640]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4608]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5536]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm13, ymm13, ymm8
	vpsllq ymm13, ymm13, 29
	vpaddq ymm3, ymm3, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4736]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4704]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4672]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4640]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5568]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm4, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4768]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4736]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4704]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4672]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5600]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm13, ymm13, ymm8
	vpsllq ymm13, ymm13, 29
	vpaddq ymm4, ymm4, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4800]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4768]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4736]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4704]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5632]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm5, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4832]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4800]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4768]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4736]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5664]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm13, ymm13, ymm8
	vpsllq ymm13, ymm13, 29
	vpaddq ymm5, ymm5, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4864]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4832]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4800]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4768]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5696]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm6, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4896]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4864]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4832]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4800]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5728]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm13, ymm13, ymm8
	vpsllq ymm13, ymm13, 29
	vpaddq ymm6, ymm6, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4928]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4896]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4864]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4832]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5760]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm7, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4960]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4928]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4896]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4864]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5792]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm13, ymm13, ymm8
	vpsllq ymm13, ymm13, 29
	vpaddq ymm7, ymm7, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4992]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4960]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4928]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4896]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5824]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm8, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+5024]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4992]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4960]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4928]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5856]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 28
	vmovdqu ymm14, YMMWORD PTR [r10+128]
	vpand ymm13, ymm13, ymm14
	vpsllq ymm13, ymm13, 29
	vpaddq ymm8, ymm8, ymm13
	vpaddq ymm0, ymm0, ymm15
	dec rsi
	jnz 2b
	vzeroupper
	ret
.p2align 4
.global protox86a_s521_core
protox86a_s521_core:
	lea r10, [rdi+8192]
.p2align 4
2:
	vpaddq ymm0, ymm0, YMMWORD PTR [r10+64]
	vpaddq ymm1, ymm1, YMMWORD PTR [r10+32]
	vpaddq ymm1, ymm1, ymm13
	vpaddq ymm2, ymm2, YMMWORD PTR [r10+32]
	vpaddq ymm2, ymm2, ymm13
	vpaddq ymm3, ymm3, YMMWORD PTR [r10+32]
	vpaddq ymm3, ymm3, ymm13
	vpaddq ymm4, ymm4, YMMWORD PTR [r10+32]
	vpaddq ymm4, ymm4, ymm13
	vpaddq ymm5, ymm5, YMMWORD PTR [r10+32]
	vpaddq ymm5, ymm5, ymm13
	vpaddq ymm6, ymm6, YMMWORD PTR [r10+32]
	vpaddq ymm6, ymm6, ymm13
	vpaddq ymm7, ymm7, YMMWORD PTR [r10+32]
	vpaddq ymm7, ymm7, ymm13
	vpaddq ymm8, ymm8, YMMWORD PTR [r10+32]
	vpaddq ymm8, ymm8, ymm13
	vpaddq ymm14, ymm14, ymm13
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+5184]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+5152]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+5120]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+5088]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+5056]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+5216]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+5184]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+5152]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+5120]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+5088]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+5056]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+5248]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+5184]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+5152]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+5120]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+5088]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+5280]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+5184]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+5152]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+5120]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+5088]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm1, YMMWORD PTR [rdi+5280]
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+5184]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+5152]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+5120]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm2, YMMWORD PTR [rdi+5280]
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+5184]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+5152]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+5120]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm3, YMMWORD PTR [rdi+5280]
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+5184]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+5152]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm4, YMMWORD PTR [rdi+5280]
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+5184]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+5152]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm14, ymm14
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+5280]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+5184]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4640]
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+5280]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+5184]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4672]
	vpmuludq ymm15, ymm15, ymm15
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+5280]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4704]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+5280]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4736]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm15, ymm15
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+5280]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4768]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+5280]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4800]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm15, ymm15
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+5280]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4832]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+5280]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4864]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm15, ymm15
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+5024]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4896]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm13, ymm13, ymm13
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+5280]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+5248]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+5216]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5312]
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4512]
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+5280]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+5248]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5344]
	vpaddq ymm13, ymm13, ymm15
	vpaddq ymm0, ymm0, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4544]
	vpmuludq ymm14, ymm14, ymm14
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+5280]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5376]
	vpaddq ymm13, ymm13, ymm15
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4576]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4544]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5408]
	vpaddq ymm13, ymm13, ymm15
	vpaddq ymm1, ymm1, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4608]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4576]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm14, ymm14
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5440]
	vpaddq ymm13, ymm13, ymm15
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4640]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4608]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4576]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5472]
	vpaddq ymm13, ymm13, ymm15
	vpaddq ymm2, ymm2, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4672]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4640]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4608]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm14, ymm14
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5504]
	vpaddq ymm13, ymm13, ymm15
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4704]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4672]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4640]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4608]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5536]
	vpaddq ymm13, ymm13, ymm15
	vpaddq ymm3, ymm3, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4736]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4704]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4672]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4640]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5568]
	vpaddq ymm13, ymm13, ymm15
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4768]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4736]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4704]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4672]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5600]
	vpaddq ymm13, ymm13, ymm15
	vpaddq ymm4, ymm4, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4800]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4768]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4736]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4704]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5632]
	vpaddq ymm13, ymm13, ymm15
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4832]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4800]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4768]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4736]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5664]
	vpaddq ymm13, ymm13, ymm15
	vpaddq ymm5, ymm5, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4864]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4832]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4800]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4768]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5696]
	vpaddq ymm13, ymm13, ymm15
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4896]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4864]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4832]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4800]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5728]
	vpaddq ymm13, ymm13, ymm15
	vpaddq ymm6, ymm6, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4928]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4896]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4864]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4832]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5760]
	vpaddq ymm13, ymm13, ymm15
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4960]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4928]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4896]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4864]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5792]
	vpaddq ymm13, ymm13, ymm15
	vpaddq ymm7, ymm7, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4992]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4960]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4928]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4896]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5824]
	vpaddq ymm13, ymm13, ymm15
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+5024]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4992]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4960]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4928]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5856]
	vpaddq ymm13, ymm13, ymm15
	vpaddq ymm8, ymm8, ymm13
	vpaddq ymm0, ymm0, ymm15
	dec rsi
	jnz 2b
	vzeroupper
	ret
"#
);

#[cfg(target_arch = "x86_64")]
unsafe extern "C" {
    fn protox86a_calib(buf: *mut u64, iters: u64);
    fn protox86a_m384(buf: *mut u64, iters: u64);
    fn protox86a_m384_core(buf: *mut u64, iters: u64);
    fn protox86a_s384(buf: *mut u64, iters: u64);
    fn protox86a_s384_core(buf: *mut u64, iters: u64);
    fn protox86a_m521(buf: *mut u64, iters: u64);
    fn protox86a_m521_core(buf: *mut u64, iters: u64);
    fn protox86a_s521(buf: *mut u64, iters: u64);
    fn protox86a_s521_core(buf: *mut u64, iters: u64);
}

#[cfg(target_arch = "x86_64")]
pub fn bench(c: &mut Criterion) {
    if !std::is_x86_feature_detected!("avx2") {
        return;
    }
    let mut buf = vec![0u64; 2048];
    let mut s = 0x1234_5678_9abc_def0u64;
    for w in buf.iter_mut() {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        *w = (s >> 6) & 0x0000_ffff_ffff_ffff;
    }
    let ks: &[(&str, unsafe extern "C" fn(*mut u64, u64))] = &[
        ("calib", protox86a_calib),
        ("m384", protox86a_m384),
        ("m384_core", protox86a_m384_core),
        ("s384", protox86a_s384),
        ("s384_core", protox86a_s384_core),
        ("m521", protox86a_m521),
        ("m521_core", protox86a_m521_core),
        ("s521", protox86a_s521),
        ("s521_core", protox86a_s521_core),
    ];
    for (n, f) in ks {
        let mut g = c.benchmark_group(format!("protox86a_{n}"));
        g.bench_function(criterion::BenchmarkId::new(crate::VG, 64), |b| {
            b.iter(|| unsafe { f(buf.as_mut_ptr(), 64) })
        });
        g.finish();
    }
}

#[cfg(not(target_arch = "x86_64"))]
pub fn bench(_: &mut Criterion) {}
