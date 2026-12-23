//! Prototype: orders of the interleaved Keccak-f[1600] rounds (registers only).
use criterion::Criterion;
use std::arch::{asm, global_asm};

global_asm!(include_str!("kperm.s"), options(att_syntax, raw));

unsafe extern "C" {
    fn us8(); fn ux8(); fn a3w8(); fn b3w4(); fn a3w4(); fn th8(); fn zn8(); fn us4(); fn ux4(); fn th4(); fn zn4();
}

pub fn bench(c: &mut Criterion) {
    if !std::arch::is_x86_feature_detected!("avx512vl") {
        return;
    }
    let all: [(&str, unsafe extern "C" fn()); 11] = [
        ("kperm_us8", us8), ("kperm_ux8", ux8), ("kperm_th8", th8), ("kperm_zn8", zn8),
        ("kperm_a8", a3w8), ("kperm_b4", b3w4), ("kperm_a4", a3w4), ("kperm_us4", us4), ("kperm_ux4", ux4), ("kperm_th4", th4), ("kperm_zn4", zn4),
    ];
    for (name, f) in all {
        let mut g = c.benchmark_group(name);
        g.bench_function("verified-garbage/200", |b| {
            b.iter(|| {
                for _ in 0..100 {
                    unsafe { asm!("call {}", in(reg) f, clobber_abi("C")) }
                }
            })
        });
        g.finish();
    }
}
