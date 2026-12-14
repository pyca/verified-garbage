//! `bench-paired ROW [SLOW_PERCENT]`: times ROW of base and of head in short
//! alternating batches of one process, printing each quad's four times (ns)
//! as `b1 h1 h2 b2`, in that meaning whichever side ran first. With
//! SLOW_PERCENT, every head operation also spins for that share of the
//! operation's time, a known slowdown.
use std::hint::black_box;
use std::time::{Duration, Instant};

/// A batch is at least this long, and a row runs for `ROW_TIME`, in at least
/// `MIN_QUADS` quads.
const BATCH: Duration = Duration::from_millis(2);
const ROW_TIME: Duration = Duration::from_millis(1500);
const MIN_QUADS: usize = 11;

macro_rules! side {
    ($side:ident, $lib:ident) => {
        mod $side {
            use std::hint::black_box;

            macro_rules! mlkem {
                ($op:expr, $m:ident, $dk:ident, $ek:ident) => {{
                    use $lib::$m::{$dk, $ek};
                    let seed = [0x42; 64];
                    let dk: &'static $dk = Box::leak(Box::new($dk::from_seed(&seed).unwrap()));
                    let ek: &'static $ek = Box::leak(Box::new($ek::from_bytes(dk.encapsulation_key().as_bytes()).unwrap()));
                    let (_, ct) = ek.encapsulate().unwrap();
                    let bytes = *ek.as_bytes();
                    match $op {
                        "keygen" => Some(Box::new(move || { black_box($dk::from_seed(black_box(&seed)).unwrap()); }) as Box<dyn FnMut()>),
                        "encaps" => Some(Box::new(move || { black_box(black_box(ek).encapsulate().unwrap()); }) as _),
                        "encaps_from_bytes" => Some(Box::new(move || {
                            black_box($ek::from_bytes(black_box(&bytes)).unwrap().encapsulate().unwrap());
                        }) as _),
                        "decaps" => Some(Box::new(move || { black_box(dk.decapsulate(black_box(&ct)).unwrap()); }) as _),
                        _ => None,
                    }
                }};
            }
            macro_rules! slhdsa {
                ($op:expr, $m:ident, $sk:ident, $vk:ident) => {{
                    use $lib::$m::{$sk, $vk};
                    let seeds = [0x42; 3 * $sk::SEED_SIZE];
                    let key = $sk::from_seeds(&seeds);
                    let pk = $vk::from_bytes(key.verifying_key().as_bytes());
                    let msg = [0x5a; 64];
                    let sig = key.sign_deterministic(&msg, b"").unwrap();
                    match $op {
                        "keygen" => Some(Box::new(move || { black_box($sk::from_seeds(black_box(&seeds))); }) as Box<dyn FnMut()>),
                        "sign" => Some(Box::new(move || { black_box(key.sign(black_box(&msg), b"").unwrap()); }) as _),
                        "sign_deterministic" => Some(Box::new(move || {
                            black_box(key.sign_deterministic(black_box(&msg), b"").unwrap());
                        }) as _),
                        "verify" => Some(Box::new(move || pk.verify(black_box(&msg), b"", black_box(&sig)).unwrap()) as _),
                        _ => None,
                    }
                }};
            }
            fn argon2(name: &str, memory: u32) -> Option<Box<dyn FnMut()>> {
                use $lib::kdf::argon2::{Params, Variant, derive, verify};
                let (name, verifying) = name.strip_suffix("-verify").map_or((name, false), |n| (n, true));
                let variant = match name {
                    "argon2d" => Variant::Argon2d,
                    "argon2i" => Variant::Argon2i,
                    "argon2id" => Variant::Argon2id,
                    _ => return None,
                };
                let params = Params { variant, iterations: 3, memory_kib: memory, lanes: 1 };
                let mut out = [0u8; 32];
                derive(&params, b"password", b"saltsalt", usize::MAX, &mut out).unwrap();
                if verifying {
                    return Some(Box::new(move || {
                        verify(&params, black_box(b"password"), black_box(b"saltsalt"), usize::MAX, black_box(&out)).unwrap()
                    }));
                }
                Some(Box::new(move || {
                    derive(&params, black_box(b"password"), black_box(b"saltsalt"), usize::MAX, &mut out).unwrap()
                }))
            }
            pub fn row(name: &str) -> Option<Box<dyn FnMut()>> {
                if let Some((g, m)) = name.split_once('/') {
                    if g.starts_with("argon2") {
                        return argon2(g, m.parse().ok()?);
                    }
                }
                if let Some(op) = name.strip_prefix("mlkem768_") {
                    return mlkem!(op, mlkem768, DecapsulationKey768, EncapsulationKey768);
                }
                if let Some(op) = name.strip_prefix("mlkem1024_") {
                    return mlkem!(op, mlkem1024, DecapsulationKey1024, EncapsulationKey1024);
                }
                if let Some(op) = name.strip_prefix("slhdsa_shake_128f_") {
                    return slhdsa!(op, slhdsa_shake_128f, SigningKey128f, VerifyingKey128f);
                }
                if let Some(op) = name.strip_prefix("slhdsa_shake_128s_") {
                    return slhdsa!(op, slhdsa_shake_128s, SigningKey128s, VerifyingKey128s);
                }
                if let Some(op) = name.strip_prefix("slhdsa_shake_256s_") {
                    return slhdsa!(op, slhdsa_shake_256s, SigningKey256s, VerifyingKey256s);
                }
                None
            }
        }
    };
}
side!(base, vg_base);
side!(head, vg_head);

fn spin(n: u64) {
    let mut x = black_box(1u64);
    for _ in 0..n {
        x = black_box(x.wrapping_mul(6364136223846793005).wrapping_add(1));
    }
}

fn batch(f: &mut dyn FnMut(), n: u64) -> Duration {
    let t = Instant::now();
    for _ in 0..n {
        f();
    }
    t.elapsed()
}

/// The fastest of `k` batches.
fn fastest(f: &mut dyn FnMut(), n: u64, k: usize) -> Duration {
    (0..k).map(|_| batch(f, n)).min().unwrap()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let slow: f64 = args.get(2).map_or(0.0, |s| s.parse().unwrap());
    let mut b = base::row(&args[1]).expect("no such row");
    let mut h = head::row(&args[1]).expect("no such row");
    b();
    h();
    let mut n = 1;
    while fastest(&mut *b, n, 3) < BATCH {
        n *= 2;
    }
    if slow > 0.0 {
        let op = fastest(&mut *b, n, 20).as_secs_f64() / n as f64;
        let one = fastest(&mut || spin(1_000_000), 1, 20).as_secs_f64() / 1e6;
        let spins = (op * slow / 100.0 / one).round() as u64;
        let mut inner = h;
        h = Box::new(move || {
            inner();
            spin(spins);
        });
    }
    let start = Instant::now();
    let mut quad = 0;
    while quad < MIN_QUADS || start.elapsed() < ROW_TIME {
        let (x, y): (&mut dyn FnMut(), &mut dyn FnMut()) = if quad % 2 == 0 { (&mut *b, &mut *h) } else { (&mut *h, &mut *b) };
        let (x1, y1) = (batch(x, n), batch(y, n));
        let (y2, x2) = (batch(y, n), batch(x, n));
        let (b1, h1, h2, b2) = if quad % 2 == 0 { (x1, y1, y2, x2) } else { (y1, x1, x2, y2) };
        let ns = |d: Duration| d.as_nanos() as f64 / n as f64;
        println!("{:.1} {:.1} {:.1} {:.1}", ns(b1), ns(h1), ns(h2), ns(b2));
        quad += 1;
    }
}
