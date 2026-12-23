//! Prototype: orders of the interleaved Keccak-f[1600] rounds (registers only).
use criterion::Criterion;
use std::arch::{asm, global_asm};

global_asm!(include_str!("kperm.s"), options(att_syntax, raw));

unsafe extern "C" {
    fn us8(); fn th8(); fn zn8(); fn us4(); fn th4(); fn zn4(); fn zx8(); fn zy8(); fn zx4(); fn zy4(); fn nw8(); fn nw4();
}

pub fn bench(c: &mut Criterion) {
    if !std::arch::is_x86_feature_detected!("avx512vl") {
        return;
    }
    let all: [(&str, unsafe extern "C" fn()); 12] = [("kperm_us8", us8), ("kperm_th8", th8), ("kperm_zn8", zn8), ("kperm_us4", us4), ("kperm_th4", th4), ("kperm_zn4", zn4), ("kperm_zx8", zx8), ("kperm_zy8", zy8), ("kperm_zx4", zx4), ("kperm_zy4", zy4), ("kperm_nw8", nw8), ("kperm_nw4", nw4)];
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
