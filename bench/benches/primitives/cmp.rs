//! Prototype, not for merging: our one-shot operations against crypto-notes',
//! and where ours spend their time, sampled.
use std::hint::black_box;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;
use verified_garbage::{mldsa44, mldsa65, mldsa87, mlkem768};

unsafe extern "C" {
    fn fastpq_cpu() -> u32;
    fn fastpq_mldsa44_keygen(cpu: u32, pk: *mut u8, sk: *mut u8, seed: *const u8) -> i32;
    fn fastpq_mldsa65_keygen(cpu: u32, pk: *mut u8, sk: *mut u8, seed: *const u8) -> i32;
    fn fastpq_mldsa87_keygen(cpu: u32, pk: *mut u8, sk: *mut u8, seed: *const u8) -> i32;
    fn fastpq_mldsa44_sign(cpu: u32, sig: *mut u8, sk: *const u8, m: *const u8, n: usize, c: *const u8, cn: usize, r: *const u8) -> i32;
    fn fastpq_mldsa65_sign(cpu: u32, sig: *mut u8, sk: *const u8, m: *const u8, n: usize, c: *const u8, cn: usize, r: *const u8) -> i32;
    fn fastpq_mldsa87_sign(cpu: u32, sig: *mut u8, sk: *const u8, m: *const u8, n: usize, c: *const u8, cn: usize, r: *const u8) -> i32;
    fn fastpq_mldsa44_verify(cpu: u32, pk: *const u8, sig: *const u8, m: *const u8, n: usize, c: *const u8, cn: usize) -> i32;
    fn fastpq_mldsa65_verify(cpu: u32, pk: *const u8, sig: *const u8, m: *const u8, n: usize, c: *const u8, cn: usize) -> i32;
    fn fastpq_mldsa87_verify(cpu: u32, pk: *const u8, sig: *const u8, m: *const u8, n: usize, c: *const u8, cn: usize) -> i32;
    fn fastpq_mlkem768_keygen(cpu: u32, ek: *mut u8, dk: *mut u8, seed: *const u8);
    fn fastpq_mlkem768_encaps(cpu: u32, ct: *mut u8, key: *mut u8, ek: *const u8, m: *const u8) -> i32;
    fn fastpq_mlkem768_decaps(cpu: u32, key: *mut u8, ct: *const u8, dk: *const u8) -> i32;
    fn sigaction(sig: i32, act: *const Act, old: *mut Act) -> i32;
    fn setitimer(which: i32, new: *const [i64; 4], old: *mut [i64; 4]) -> i32;
}
#[repr(C)]
struct Act {
    f: usize,
    mask: [u64; 16],
    flags: i32,
    restorer: usize,
}
static N: AtomicUsize = AtomicUsize::new(0);
static PCS: [AtomicUsize; 1 << 16] = [const { AtomicUsize::new(0) }; 1 << 16];
#[cfg(target_arch = "aarch64")]
const PC: usize = 440;
#[cfg(not(target_arch = "aarch64"))]
const PC: usize = 168;
extern "C" fn tick(_: i32, _: *const u8, uc: *const u8) {
    let i = N.fetch_add(1, Ordering::Relaxed);
    if i < PCS.len() {
        PCS[i].store(unsafe { *(uc.add(PC) as *const usize) }, Ordering::Relaxed);
    }
}
fn time(mut f: impl FnMut()) -> f64 {
    let mut best = f64::MAX;
    for _ in 0..15 {
        let t = Instant::now();
        for _ in 0..64 {
            f();
        }
        best = best.min(t.elapsed().as_secs_f64() * 1e6 / 64.0);
    }
    best
}
fn profile(name: &str, mut f: impl FnMut()) {
    N.store(0, Ordering::Relaxed);
    let on = [0, 500, 0, 500];
    unsafe { setitimer(2, &on, std::ptr::null_mut()) };
    let t = Instant::now();
    while t.elapsed().as_secs_f64() < 6.0 {
        f();
    }
    unsafe { setitimer(2, &[0; 4], std::ptr::null_mut()) };
    let n = N.load(Ordering::Relaxed).min(PCS.len());
    let nm = std::process::Command::new("nm").args(["-n", "--defined-only", "/proc/self/exe"]).output();
    let exe = std::env::current_exe().unwrap();
    let nm = nm.ok().filter(|o| !o.stdout.is_empty()).unwrap_or_else(|| std::process::Command::new("nm").args(["-n", "--defined-only"]).arg(exe).output().unwrap());
    let syms: Vec<(usize, String)> = String::from_utf8_lossy(&nm.stdout)
        .lines()
        .filter_map(|l| {
            let mut w = l.split(' ');
            Some((usize::from_str_radix(w.next()?, 16).ok()?, w.nth(1)?.to_string()))
        })
        .collect();
    let probe = fastpq_cpu as *const () as usize;
    let at = syms.iter().find(|s| s.1 == "fastpq_cpu").unwrap().0;
    let base = probe - at;
    let mut count = std::collections::HashMap::new();
    for p in &PCS[..n] {
        let p = p.load(Ordering::Relaxed).wrapping_sub(base);
        let i = syms.partition_point(|s| s.0 <= p);
        let s = if i == 0 || p > syms[syms.len() - 1].0 + (1 << 16) { "?" } else { &syms[i - 1].1 };
        let s = s.rfind("vg_").map_or(s, |j| &s[j..]);
        *count.entry(s.to_string()).or_insert(0usize) += 1;
    }
    let mut hot = std::collections::HashMap::new();
    for p in &PCS[..n] {
        let p = p.load(Ordering::Relaxed).wrapping_sub(base);
        let i = syms.partition_point(|s| s.0 <= p);
        if i > 0 {
            *hot.entry((i - 1, (p - syms[i - 1].0) / 32)).or_insert(0usize) += 1;
        }
    }
    let mut h: Vec<_> = hot.into_iter().filter(|x| x.1 * 1000 >= n).collect();
    h.sort();
    for ((i, o), k) in h {
        if !syms[i].1.contains("keccak") {
            eprintln!("HOT {name} {:5.2}% {} +{}", 100.0 * k as f64 / n as f64, syms[i].1.rfind("vg_").map_or(&syms[i].1[..], |j| &syms[i].1[j..]), o * 8);
        }
    }
    let mut c: Vec<_> = count.into_iter().collect();
    c.sort_by_key(|x| std::cmp::Reverse(x.1));
    for (s, k) in c.iter().take(18) {
        eprintln!("PROF {name} {:5.1}% {s}", 100.0 * *k as f64 / n as f64);
    }
}
macro_rules! dsa {
    ($m:ident, $sk:ident, $vk:ident, $kg:ident, $sg:ident, $vf:ident, $pk:expr, $skl:expr, $sigl:expr) => {{
        let cpu = unsafe { fastpq_cpu() };
        let seed = [7u8; 32];
        let n = stringify!($m);
        let (mut pk, mut sk, mut sig) = (vec![0u8; $pk], vec![0u8; $skl], vec![0u8; $sigl]);
        let mut i = 0u64;
        let mut next = || {
            i += 1;
            let mut s = seed;
            s[..8].copy_from_slice(&i.to_le_bytes());
            s
        };
        let a = time(|| {
            black_box($m::$sk::from_seed(&next()).unwrap());
        });
        let b = time(|| unsafe {
            $kg(cpu, pk.as_mut_ptr(), sk.as_mut_ptr(), next().as_ptr());
        });
        eprintln!("CMP {n} keygen ours {a:.2} theirs {b:.2} ratio {:.2}", a / b);
        let k = $m::$sk::from_seed(&seed).unwrap();
        unsafe { $kg(cpu, pk.as_mut_ptr(), sk.as_mut_ptr(), seed.as_ptr()) };
        assert_eq!(&pk[..], &k.verifying_key().as_bytes()[..]);
        let mut j = 0u32;
        let a = time(|| {
            j = (j + 1) % 64;
            black_box(k.sign_deterministic(&j.to_le_bytes(), b"").unwrap());
        });
        let rnd = [0u8; 32];
        let b = time(|| unsafe {
            j = (j + 1) % 64;
            $sg(cpu, sig.as_mut_ptr(), sk.as_ptr(), j.to_le_bytes().as_ptr(), 4, b"".as_ptr(), 0, rnd.as_ptr());
        });
        assert_eq!(&sig[..], &k.sign_deterministic(&j.to_le_bytes(), b"").unwrap()[..]);
        eprintln!("CMP {n} sign ours {a:.2} theirs {b:.2} ratio {:.2}", a / b);
        let m = j.to_le_bytes();
        let sg: [u8; $sigl] = sig[..].try_into().unwrap();
        let pkb: [u8; $pk] = pk[..].try_into().unwrap();
        let a = time(|| $m::$vk::from_bytes(black_box(&pkb)).verify(&m, b"", &sg).unwrap());
        let b = time(|| unsafe {
            black_box($vf(cpu, pk.as_ptr(), sig.as_ptr(), m.as_ptr(), 4, b"".as_ptr(), 0));
        });
        eprintln!("CMP {n} load+verify ours {a:.2} theirs {b:.2} ratio {:.2}", a / b);
        profile(concat!(stringify!($m), "-keygen"), || {
            black_box($m::$sk::from_seed(&seed).unwrap());
        });
        profile(concat!(stringify!($m), "-sign"), || {
            j = (j + 1) % 64;
            black_box(k.sign_deterministic(&j.to_le_bytes(), b"").unwrap());
        });
        profile(concat!(stringify!($m), "-verify"), || $m::$vk::from_bytes(black_box(&pkb)).verify(&m, b"", &sg).unwrap());
        profile(concat!("theirs-", stringify!($m), "-keygen"), || unsafe {
            $kg(cpu, pk.as_mut_ptr(), sk.as_mut_ptr(), seed.as_ptr());
        });
        profile(concat!("theirs-", stringify!($m), "-sign"), || unsafe {
            j = (j + 1) % 64;
            $sg(cpu, sig.as_mut_ptr(), sk.as_ptr(), j.to_le_bytes().as_ptr(), 4, b"".as_ptr(), 0, rnd.as_ptr());
        });
        profile(concat!("theirs-", stringify!($m), "-verify"), || unsafe {
            black_box($vf(cpu, pk.as_ptr(), sg.as_ptr(), m.as_ptr(), 4, b"".as_ptr(), 0));
        });
    }};
}
#[cfg(target_arch = "x86_64")]
std::arch::global_asm!(include_str!("kk.s"));
#[cfg(target_arch = "x86_64")]
unsafe extern "C" {
    fn vgk_o4(a: *mut u8, b: *mut u8, r: *const u8, e: *const u8);
    fn vgk_o8(a: *mut u8, b: *mut u8, r: *const u8, e: *const u8);
    fn vgk_z4(a: *mut u8, b: *mut u8, r: *const u8, e: *const u8);
    fn vgk_z8(a: *mut u8, b: *mut u8, r: *const u8, e: *const u8);
    fn fastpq_keccak_run8_zen(s: *mut u8, o: *mut u8, a: *const u8, b: *const u8, n: usize, step: usize);
    fn fastpq_keccak_run4_zen(s: *mut u8, o: *mut u8, a: *const u8, b: *const u8, n: usize, step: usize);
}
#[repr(align(64))]
struct K([u8; 16384]);
#[cfg(target_arch = "x86_64")]
fn keccaks() {
    if !std::arch::is_x86_feature_detected!("avx512vl") {
        return;
    }
    let (mut s, mut o, r) = (Box::new(K([1; 16384])), Box::new(K([0; 16384])), Box::new(K([3; 16384])));
    let (s, o, r) = (s.0.as_mut_ptr(), o.0.as_mut_ptr(), r.0.as_ptr());
    for _ in 0..2 {
        for (n, f) in [("ours4", vgk_o4 as unsafe extern "C" fn(_, _, _, _)), ("ours8", vgk_o8), ("zenorder4", vgk_z4), ("zenorder8", vgk_z8)] {
            let t = time(|| unsafe {
                for _ in 0..5 {
                    f(s, s.add(800), r, r.add(768));
                }
            });
            eprintln!("CMP perm {n} {:.1} ns", t * 200.0);
        }
        let t = time(|| unsafe { fastpq_keccak_run8_zen(s, o, r, r, 768 + 5, 168) });
        eprintln!("CMP perm theirs8 {:.1} ns", t * 200.0);
        let t = time(|| unsafe { fastpq_keccak_run4_zen(s, o, r, r, 768 + 5, 168) });
        eprintln!("CMP perm theirs4 {:.1} ns", t * 200.0);
    }
}
#[cfg(not(target_arch = "x86_64"))]
fn keccaks() {}
pub fn run() {
    keccaks();
    let act = Act { f: tick as *const () as usize, mask: [0; 16], flags: 4 | 0x1000_0000, restorer: 0 };
    unsafe { sigaction(27, &act, std::ptr::null_mut()) };
    for l in std::fs::read_to_string("/proc/cpuinfo").unwrap().lines().filter(|l| l.starts_with("model name") || l.starts_with("CPU part")).take(1) {
        eprintln!("CMP {l}");
    }
    #[cfg(any())]
    dsa!(mldsa44, SigningKey44, VerifyingKey44, fastpq_mldsa44_keygen, fastpq_mldsa44_sign, fastpq_mldsa44_verify, 1312, 2560, 2420);
    #[cfg(any())]
    dsa!(mldsa65, SigningKey65, VerifyingKey65, fastpq_mldsa65_keygen, fastpq_mldsa65_sign, fastpq_mldsa65_verify, 1952, 4032, 3309);
    #[cfg(any())]
    dsa!(mldsa87, SigningKey87, VerifyingKey87, fastpq_mldsa87_keygen, fastpq_mldsa87_sign, fastpq_mldsa87_verify, 2592, 4896, 4627);
    let cpu = unsafe { fastpq_cpu() };
    let seed = [9u8; 64];
    let (mut ek, mut dk, mut ct, mut key) = ([0u8; 1184], [0u8; 2400], [0u8; 1088], [0u8; 32]);
    let a = time(|| {
        black_box(mlkem768::DecapsulationKey768::from_seed(black_box(&seed)).unwrap());
    });
    let b = time(|| unsafe { fastpq_mlkem768_keygen(cpu, ek.as_mut_ptr(), dk.as_mut_ptr(), seed.as_ptr()) });
    eprintln!("CMP mlkem768 keygen ours {a:.2} theirs {b:.2} ratio {:.2}", a / b);
    let k = mlkem768::DecapsulationKey768::from_seed(&seed).unwrap();
    let a = time(|| {
        black_box(mlkem768::EncapsulationKey768::from_bytes(black_box(&ek)).unwrap().encapsulate().unwrap());
    });
    let b = time(|| unsafe {
        fastpq_mlkem768_encaps(cpu, ct.as_mut_ptr(), key.as_mut_ptr(), ek.as_ptr(), seed.as_ptr());
    });
    eprintln!("CMP mlkem768 load+encaps ours {a:.2} theirs {b:.2} ratio {:.2} (ours draws randomness)", a / b);
    let a = time(|| {
        black_box(k.decapsulate(black_box(&ct)).unwrap());
    });
    let b = time(|| unsafe {
        fastpq_mlkem768_decaps(cpu, key.as_mut_ptr(), ct.as_ptr(), dk.as_ptr());
    });
    assert_eq!(k.decapsulate(&ct).unwrap(), key);
    eprintln!("CMP mlkem768 decaps ours {a:.2} theirs {b:.2} ratio {:.2} (theirs reads an encoded key)", a / b);
    profile("mlkem768-keygen", || {
        black_box(mlkem768::DecapsulationKey768::from_seed(black_box(&seed)).unwrap());
    });
    profile("mlkem768-encaps", || {
        black_box(mlkem768::EncapsulationKey768::from_bytes(black_box(&ek)).unwrap().encapsulate().unwrap());
    });
    profile("mlkem768-decaps", || {
        black_box(k.decapsulate(black_box(&ct)).unwrap());
    });
    profile("theirs-mlkem768-keygen", || unsafe { fastpq_mlkem768_keygen(cpu, ek.as_mut_ptr(), dk.as_mut_ptr(), seed.as_ptr()) });
    profile("theirs-mlkem768-encaps", || unsafe {
        fastpq_mlkem768_encaps(cpu, ct.as_mut_ptr(), key.as_mut_ptr(), ek.as_ptr(), seed.as_ptr());
    });
    profile("theirs-mlkem768-decaps", || unsafe {
        fastpq_mlkem768_decaps(cpu, key.as_mut_ptr(), ct.as_ptr(), dk.as_ptr());
    });
}
