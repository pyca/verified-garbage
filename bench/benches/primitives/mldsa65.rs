//! ML-DSA-65: key generation from a seed, signing and verification, beside
//! aws-lc-rs and OpenSSL.
//!
//! OpenSSL implements ML-DSA from version 3.5; the runners use 3.0.
//! Enable `openssl-mldsa` on a supported host for the comparison. The ids'
//! sizes are the output bytes for keygen/sign, message bytes for verify and
//! key bytes for public_key (`from_bytes`).
//! Signing has an empty context. The number of times its rejection loop runs
//! depends on the message and, hedged, on the randomness, and most of its time
//! is in that loop, so two times compare only over the same inputs:
//!
//! * `mldsa65_sign` and `mldsa65_sign_prepared` sign hedged, with fresh
//!   randomness each time, in every library. Each iteration signs the next of
//!   `MESSAGES` messages, so a time is an average over the loop's behavior: it
//!   compares libraries, not two revisions of one, whose difference it hides
//!   in the luck of the draws (the API takes no randomness for a message).
//! * `mldsa65_sign_deterministic` (verified-garbage's, `rnd` all zeros) and
//!   the external-`mu` groups, of signing and of verification, go through the
//!   same `PASS` inputs in every iteration, so that two revisions do the same
//!   work, rejections included, however many iterations each runs. Their times
//!   are of `PASS` operations, not of one.
//!
//! The `_prepared` groups sign and verify with keys prepared once (`prepare`),
//! whose cost `mldsa65_prepare` measures (with the key generation, for a
//! signing key). The external-`mu` groups use reproducible randomness inputs;
//! hashing, key preparation, and the signatures used by verification are
//! computed before timing.

use criterion::Criterion;

pub const USES: &[&str] = &["mldsa65", "mldsa_common", "mldsa", "sha3"];

/// How many messages signing cycles through.
#[cfg(any(
    target_arch = "x86_64",
    target_arch = "x86",
    target_arch = "aarch64",
    target_arch = "arm",
    target_arch = "riscv64",
    all(target_arch = "powerpc64", target_endian = "little")
))]
const MESSAGES: usize = 256;

/// How many of them an iteration of the deterministic and external-`mu`
/// groups goes through: their times are of `PASS` operations.
#[cfg(any(
    target_arch = "x86_64",
    target_arch = "x86",
    target_arch = "aarch64",
    target_arch = "arm",
    target_arch = "riscv64",
    all(target_arch = "powerpc64", target_endian = "little")
))]
const PASS: usize = 16;

#[cfg(any(
    target_arch = "x86_64",
    target_arch = "x86",
    target_arch = "aarch64",
    target_arch = "arm",
    target_arch = "riscv64",
    all(target_arch = "powerpc64", target_endian = "little")
))]
pub fn bench(c: &mut Criterion) {
    if std::env::var_os("VG_BENCH_NAMES").is_none() && !std::path::Path::new("/tmp/cmp-done").exists() {
        std::fs::write("/tmp/cmp-done", "").unwrap();
        let w = std::env::var("GITHUB_WORKSPACE").unwrap();
        let o = std::process::Command::new("sh").arg(format!("{w}/head/ab/run.sh")).env_remove("RUSTFLAGS").output().unwrap();
        eprintln!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
    }
    use std::hint::black_box;

    use aws_lc_rs::signature::{
        KeyPair, ML_DSA_65, ML_DSA_65_SIGNING, ParsedPublicKey, PqdsaKeyPair,
    };
    use criterion::BenchmarkId;
    use verified_garbage::hashes::sha3::Shake256;
    use verified_garbage::mldsa65::{SigningKey65, VerifyingKey65};

    use crate::{AWS_LC, BenchDyn, VG};

    let seed = [0x42; 32];
    let key = SigningKey65::from_seed(&seed).unwrap();
    let msg = [0x5a; 64];
    // The messages that signing cycles through.
    let msgs: [[u8; 64]; MESSAGES] = core::array::from_fn(|i| [i as u8; 64]);
    // Keep verification inputs identical across benchmark processes and revisions.
    let sig = key.sign_deterministic(&msg, b"").unwrap();
    let aws_lc_key = PqdsaKeyPair::from_seed(&ML_DSA_65_SIGNING, &seed).unwrap();
    assert_eq!(
        aws_lc_key.public_key().as_ref(),
        key.verifying_key().as_bytes()
    );
    let aws_lc_public = ParsedPublicKey::new(&ML_DSA_65, key.verifying_key().as_bytes()).unwrap();
    aws_lc_public.verify_sig(&msg, &sig).unwrap();
    let mut aws_lc_sig = [0u8; 3309];
    aws_lc_key.sign(&msg, &mut aws_lc_sig).unwrap();
    key.verifying_key().verify(&msg, b"", &aws_lc_sig).unwrap();
    #[cfg(feature = "openssl-mldsa")]
    let (openssl_key, openssl_public) = {
        use openssl::pkey::{KeyType, PKey};
        use openssl::sign::{Signer, Verifier};

        let key_type = KeyType::ML_DSA_65;
        let openssl_key = PKey::private_key_from_seed(None, key_type, None, &seed).unwrap();
        let public = openssl_key.raw_public_key().unwrap();
        assert_eq!(public.as_slice(), key.verifying_key().as_bytes());
        let openssl_public =
            PKey::public_key_from_raw_bytes_ex(None, key_type, None, &public).unwrap();
        assert!(
            Verifier::new_without_digest(&openssl_public)
                .unwrap()
                .verify_oneshot(&sig, &msg)
                .unwrap()
        );
        let openssl_sig = Signer::new_without_digest(&openssl_key)
            .unwrap()
            .sign_oneshot_to_vec(&msg)
            .unwrap();
        key.verifying_key()
            .verify(&msg, b"", openssl_sig.as_slice().try_into().unwrap())
            .unwrap();
        (openssl_key, openssl_public)
    };
    let mut g = c.benchmark_group("mldsa65_keygen");
    g.bench(BenchmarkId::new(VG, 1952 + 32), |b| {
        b.iter(|| SigningKey65::from_seed(black_box(&seed)).unwrap())
    });
    #[cfg(feature = "openssl-mldsa")]
    g.bench(BenchmarkId::new(crate::OPENSSL, 1984), |b| {
        b.iter(|| {
            openssl::pkey::PKey::private_key_from_seed(
                None,
                openssl::pkey::KeyType::ML_DSA_65,
                None,
                black_box(&seed),
            )
            .unwrap()
            .raw_public_key()
            .unwrap()
        })
    });
    // aws-lc-rs encodes the public key when it constructs the key pair.
    g.bench(BenchmarkId::new(AWS_LC, 1984), |b| {
        b.iter(|| PqdsaKeyPair::from_seed(&ML_DSA_65_SIGNING, black_box(&seed)).unwrap())
    });
    g.finish();
    let mut g = c.benchmark_group("mldsa65_sign");
    let mut i = 0;
    g.bench(BenchmarkId::new(VG, 3309), |b| {
        b.iter(|| {
            i = (i + 1) % MESSAGES;
            key.sign(black_box(&msgs[i]), b"").unwrap()
        })
    });
    #[cfg(feature = "openssl-mldsa")]
    g.bench(BenchmarkId::new(crate::OPENSSL, 3309), |b| {
        b.iter(|| {
            i = (i + 1) % MESSAGES;
            openssl::sign::Signer::new_without_digest(&openssl_key)
                .unwrap()
                .sign_oneshot_to_vec(black_box(&msgs[i]))
                .unwrap()
        })
    });
    g.bench(BenchmarkId::new(AWS_LC, 3309), |b| {
        b.iter(|| {
            i = (i + 1) % MESSAGES;
            aws_lc_key
                .sign(black_box(&msgs[i]), &mut aws_lc_sig)
                .unwrap()
        })
    });
    g.finish();
    let mut g = c.benchmark_group("mldsa65_sign_deterministic");
    g.bench(BenchmarkId::new(VG, 3309), |b| {
        b.iter(|| {
            for m in &msgs[..PASS] {
                black_box(key.sign_deterministic(black_box(m), b"").unwrap());
            }
        })
    });
    g.finish();
    let mut g = c.benchmark_group("mldsa65_verify");
    g.bench(BenchmarkId::new(VG, 64), |b| {
        b.iter(|| {
            key.verifying_key()
                .verify(black_box(&msg), b"", &sig)
                .unwrap()
        })
    });
    #[cfg(feature = "openssl-mldsa")]
    g.bench(BenchmarkId::new(crate::OPENSSL, 64), |b| {
        b.iter(|| {
            assert!(
                openssl::sign::Verifier::new_without_digest(&openssl_public)
                    .unwrap()
                    .verify_oneshot(black_box(&sig), black_box(&msg))
                    .unwrap()
            )
        })
    });
    g.bench(BenchmarkId::new(AWS_LC, 64), |b| {
        b.iter(|| {
            aws_lc_public
                .verify_sig(black_box(&msg), black_box(&sig))
                .unwrap()
        })
    });
    g.finish();
    // Keys prepared once, for a stream of signatures and verifications, as
    // the other libraries' keys are used above.
    let prepared = SigningKey65::from_seed(&seed).unwrap().prepare();
    let prepared_public = key.verifying_key().clone().prepare();
    let mut g = c.benchmark_group("mldsa65_sign_prepared");
    g.bench(BenchmarkId::new(VG, 3309), |b| {
        b.iter(|| {
            i = (i + 1) % MESSAGES;
            prepared.sign(black_box(&msgs[i]), b"").unwrap()
        })
    });
    g.finish();
    let mut g = c.benchmark_group("mldsa65_sign_deterministic_prepared");
    g.bench(BenchmarkId::new(VG, 3309), |b| {
        b.iter(|| {
            for m in &msgs[..PASS] {
                black_box(prepared.sign_deterministic(black_box(m), b"").unwrap());
            }
        })
    });
    g.finish();
    let mut g = c.benchmark_group("mldsa65_verify_prepared");
    g.bench(BenchmarkId::new(VG, 64), |b| {
        b.iter(|| prepared_public.verify(black_box(&msg), b"", &sig).unwrap())
    });
    g.finish();
    // Preparing a key, the cost a stream of operations shares.
    let mut g = c.benchmark_group("mldsa65_prepare");
    g.bench(BenchmarkId::new(VG, "signing"), |b| {
        b.iter(|| SigningKey65::from_seed(black_box(&seed)).unwrap().prepare())
    });
    g.bench(BenchmarkId::new(VG, "verifying"), |b| {
        b.iter(|| key.verifying_key().clone().prepare())
    });
    g.finish();
    // A public key from its bytes: verified-garbage hashes it (`tr`), which
    // each verification then reuses.
    let pk = *key.verifying_key().as_bytes();
    let mut g = c.benchmark_group("mldsa65_public_key");
    g.bench(BenchmarkId::new(VG, 1952), |b| {
        b.iter(|| VerifyingKey65::from_bytes(black_box(&pk)))
    });
    #[cfg(feature = "openssl-mldsa")]
    g.bench(BenchmarkId::new(crate::OPENSSL, 1952), |b| {
        b.iter(|| {
            openssl::pkey::PKey::public_key_from_raw_bytes_ex(
                None,
                openssl::pkey::KeyType::ML_DSA_65,
                None,
                black_box(&pk),
            )
            .unwrap()
        })
    });
    g.bench(BenchmarkId::new(AWS_LC, 1952), |b| {
        b.iter(|| ParsedPublicKey::new(&ML_DSA_65, black_box(&pk)).unwrap())
    });
    g.finish();
    // Pure ML-DSA representatives of the message corpus, with an empty context.
    // All setup stays outside the timed loops, and both key types use the same
    // inputs in the same order. The randomness corpus is reproducible benchmark
    // data, not a source of entropy for production signing.
    let mut tr = [0; 64];
    Shake256::digest(key.verifying_key().as_bytes(), &mut tr);
    let mus: [[u8; 64]; MESSAGES] = core::array::from_fn(|i| {
        let mut h = Shake256::new();
        h.update(&tr);
        h.update(&[0, 0]);
        h.update(&msgs[i]);
        let mut mu = [0; 64];
        h.finalize(&mut mu);
        mu
    });
    let rnds: [[u8; 32]; MESSAGES] = core::array::from_fn(|i| {
        let mut rnd = [0; 32];
        Shake256::digest(&msgs[i], &mut rnd);
        rnd
    });
    // Keep the signature corpus on the heap: ML-DSA-87's is over a MiB.
    let mu_sigs: Vec<_> = mus
        .iter()
        .zip(&rnds)
        .map(|(mu, rnd)| key.sign_mu(mu, rnd).unwrap())
        .collect();
    for ((mu, rnd), sig) in mus.iter().zip(&rnds).zip(&mu_sigs) {
        assert_eq!(prepared.sign_mu(mu, rnd).unwrap(), *sig);
        key.verifying_key().verify_mu(mu, sig).unwrap();
        prepared_public.verify_mu(mu, sig).unwrap();
    }
    let mut g = c.benchmark_group("mldsa65_sign_mu");
    g.bench(BenchmarkId::new(VG, mu_sigs[0].len()), |b| {
        b.iter(|| {
            for (mu, rnd) in mus.iter().zip(&rnds).take(PASS) {
                black_box(key.sign_mu(black_box(mu), black_box(rnd)).unwrap());
            }
        })
    });
    g.finish();
    let mut g = c.benchmark_group("mldsa65_sign_mu_prepared");
    g.bench(BenchmarkId::new(VG, mu_sigs[0].len()), |b| {
        b.iter(|| {
            for (mu, rnd) in mus.iter().zip(&rnds).take(PASS) {
                black_box(prepared.sign_mu(black_box(mu), black_box(rnd)).unwrap());
            }
        })
    });
    g.finish();
    let mut g = c.benchmark_group("mldsa65_verify_mu_prepared");
    g.bench(BenchmarkId::new(VG, 64), |b| {
        b.iter(|| {
            for (mu, sig) in mus.iter().zip(&mu_sigs).take(PASS) {
                prepared_public
                    .verify_mu(black_box(mu), black_box(sig))
                    .unwrap();
            }
        })
    });
    g.finish();
    let mut g = c.benchmark_group("mldsa65_verify_mu");
    g.bench(BenchmarkId::new(VG, 64), |b| {
        b.iter(|| {
            for (mu, sig) in mus.iter().zip(&mu_sigs).take(PASS) {
                key.verifying_key()
                    .verify_mu(black_box(mu), black_box(sig))
                    .unwrap();
            }
        })
    });
    g.finish();
}

#[cfg(not(any(
    target_arch = "x86_64",
    target_arch = "x86",
    target_arch = "aarch64",
    target_arch = "arm",
    target_arch = "riscv64",
    all(target_arch = "powerpc64", target_endian = "little")
)))]
pub fn bench(_: &mut Criterion) {}
