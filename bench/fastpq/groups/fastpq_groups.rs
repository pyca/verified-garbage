//! Measurement only (a `bench/` branch): crypto-notes' note 000003 in the
//! groups of the same operations.
use criterion::{BenchmarkId, Criterion};
use std::hint::black_box;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::BenchDyn;

const F: &str = "fastpq";
static N: AtomicU64 = AtomicU64::new(0);

fn fresh<const L: usize>() -> [u8; L] {
    let mut r = [0; L];
    r[..8].copy_from_slice(&N.fetch_add(1, Ordering::Relaxed).to_le_bytes());
    r
}

/// The target: what the library detects, or its baseline of the
/// configuration `VG_CPU_FEATURES` names.
fn cpu() -> fastpq::Cpu {
    let c = fastpq::Cpu::detect();
    let named = std::env::var("VG_CPU_FEATURES").unwrap_or_default();
    if named.is_empty() {
        return c;
    }
    // SAFETY: every AArch64 CPU has NEON; the x86-64 runners have AVX2.
    unsafe { fastpq::Cpu::named(if cfg!(target_arch = "aarch64") { 4 } else { 1 }) }
}

macro_rules! kem {
    ($c:expr, $m:ident) => {{
        use fastpq::$m as k;
        let (c, cpu) = ($c, cpu());
        let seed = [0x42; 64];
        let (mut ek, mut dk, mut ct, mut ss) = ([0; k::EK], [0; k::DK], [0; k::CT], [0; 32]);
        k::keygen(cpu, &mut ek, &mut dk, &seed);
        k::encaps(cpu, &mut ct, &mut ss, &ek, &[1; 32]).unwrap();
        let mut pd = Box::new(k::PreparedDk::new());
        let mut g = c.benchmark_group(concat!(stringify!($m), "_keygen"));
        g.bench(BenchmarkId::new(F, k::EK + 64), |b| {
            b.iter(|| pd.keygen(cpu, &mut ek, black_box(&seed)))
        });
        g.finish();
        let mut g = c.benchmark_group(concat!(stringify!($m), "_encaps_from_bytes"));
        g.bench(BenchmarkId::new(F, k::CT + 32), |b| {
            b.iter(|| k::encaps(cpu, &mut ct, &mut ss, black_box(&ek), &fresh()).unwrap())
        });
        g.finish();
        let mut g = c.benchmark_group(concat!(stringify!($m), "_decaps"));
        g.bench(BenchmarkId::new(F, 32), |b| {
            b.iter(|| pd.decaps(&mut ss, black_box(&ct)).unwrap())
        });
        g.finish();
    }};
}

macro_rules! dsa {
    ($c:expr, $m:ident) => {{
        use fastpq::$m as d;
        let (c, cpu) = ($c, cpu());
        let seed = [0x42; 32];
        let msg = [0x5a; 64];
        let (mut pk, mut sk, mut sig) = ([0; d::PK], [0; d::SK], [0; d::SIG]);
        d::keygen(cpu, &mut pk, &mut sk, &seed).unwrap();
        d::sign(cpu, &mut sig, &sk, &msg, b"", &[0; 32]).unwrap();
        let mut s = Box::new(d::Signer::new());
        s.prepare(cpu, &sk).unwrap();
        let mut v = Box::new(d::Verifier::new());
        v.prepare(cpu, &pk).unwrap();
        let mut g = c.benchmark_group(concat!(stringify!($m), "_verify"));
        g.bench(BenchmarkId::new(F, 64), |b| {
            b.iter(|| d::verify(cpu, &pk, &sig, black_box(&msg), b"").unwrap())
        });
        g.finish();
        let mut g = c.benchmark_group(concat!(stringify!($m), "_verify_prepared"));
        g.bench(BenchmarkId::new(F, 64), |b| {
            b.iter(|| v.verify(&sig, black_box(&msg), b"").unwrap())
        });
        g.finish();
        let mut g = c.benchmark_group(concat!(stringify!($m), "_keygen"));
        g.bench(BenchmarkId::new(F, d::PK + 32), |b| {
            b.iter(|| d::keygen(cpu, &mut pk, &mut sk, black_box(&seed)).unwrap())
        });
        g.finish();
        let mut g = c.benchmark_group(concat!(stringify!($m), "_sign"));
        g.bench(BenchmarkId::new(F, d::SIG), |b| {
            b.iter(|| d::sign(cpu, &mut sig, &sk, black_box(&msg), b"", &fresh()).unwrap())
        });
        g.finish();
        let mut g = c.benchmark_group(concat!(stringify!($m), "_sign_prepared"));
        g.bench(BenchmarkId::new(F, d::SIG), |b| {
            b.iter(|| s.sign(&mut sig, black_box(&msg), b"", &fresh()).unwrap())
        });
        g.finish();
    }};
}

pub fn mlkem768(c: &mut Criterion) {
    kem!(c, mlkem768);
}
pub fn mlkem1024(c: &mut Criterion) {
    kem!(c, mlkem1024);
}
pub fn mldsa44(c: &mut Criterion) {
    dsa!(c, mldsa44);
}
pub fn mldsa65(c: &mut Criterion) {
    dsa!(c, mldsa65);
}
pub fn mldsa87(c: &mut Criterion) {
    dsa!(c, mldsa87);
}

/// One hash: 1088 bytes are eight blocks of SHAKE256's rate, and a ninth.
pub fn sha3(c: &mut Criterion) {
    let cpu = cpu();
    for n in [135, 1024, 16384] {
        let m = vec![0x5a; n];
        let mut out = [0; 32];
        let mut g = c.benchmark_group("sha3-256");
        g.throughput(criterion::Throughput::Bytes(n as u64));
        g.bench(BenchmarkId::new(F, n), |b| {
            b.iter(|| {
                let mut h = fastpq::sha3::sha3_256(cpu);
                h.absorb(black_box(&m));
                h.finish(&mut out);
            })
        });
        g.finish();
    }
}
