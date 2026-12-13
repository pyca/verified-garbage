//! ECDSA over P-384 with SHA-384, and P-384 public keys, beside OpenSSL
//! and aws-lc-rs.

use criterion::Criterion;

/// The module `ecdsa_p384`, the tables of functions (`fn_tables`), the
/// curve's arithmetic (`ec_p384`), and the HMAC and hash functions it
/// signs with through their tables (their generated modules).
pub const USES: &[&str] = &[
    "ecdsa_p384",
    "fn_tables",
    "ec_p384",
    "hmac_sha384",
    "sha512",
];

/// For each hash function, signing a message: deterministically (RFC 6979),
/// and in OpenSSL and aws-lc-rs with a random `k` (their default; aws-lc-rs
/// has no deterministic signing); and verifying a signature, with the public
/// key decoded and checked in each verification, as the verified code does.
#[cfg(any(
    target_arch = "x86_64",
    target_arch = "x86",
    target_arch = "aarch64",
    target_arch = "arm",
    all(target_arch = "powerpc64", target_endian = "little"),
    target_arch = "riscv64"
))]
pub fn bench(c: &mut Criterion) {
    use std::hint::black_box;

    use aws_lc_rs::agreement::{self, ECDH_P384};
    use aws_lc_rs::signature::{ECDSA_P384_SHA384_ASN1, ECDSA_P384_SHA384_FIXED_SIGNING};
    use criterion::BenchmarkId;
    use openssl::bn::{BigNum, BigNumContext};
    use openssl::ec::{EcGroup, EcPoint, PointConversionForm};
    use openssl::hash::MessageDigest;
    use openssl::nid::Nid;
    use verified_garbage::ec::{P384, PrivateKey};
    use verified_garbage::hashes::sha384::Sha384;

    use crate::{AWS_LC, BenchDyn, OPENSSL, VG};

    let d = [0x42; 48];
    hash::<Sha384>(
        c,
        "sha384",
        MessageDigest::sha384(),
        Some(&ECDSA_P384_SHA384_FIXED_SIGNING),
        &ECDSA_P384_SHA384_ASN1,
        &d,
    );

    // The public key of a private key, uncompressed: in OpenSSL, `[d]G` and
    // its encoding. The ids' size is the bytes of the public key.
    let group = EcGroup::from_curve_name(Nid::SECP384R1).unwrap();
    let mut ctx = BigNumContext::new().unwrap();
    let mut g = c.benchmark_group("ec_p384_public_key");
    g.bench(BenchmarkId::new(VG, 97), |b| {
        b.iter(|| {
            PrivateKey::<P384>::from_bytes(black_box(&d))
                .public_key()
                .unwrap()
        })
    });
    g.bench(BenchmarkId::new(OPENSSL, 97), |b| {
        b.iter(|| {
            let d = BigNum::from_slice(black_box(&d)).unwrap();
            let mut q = EcPoint::new(&group).unwrap();
            q.mul_generator2(&group, &d, &mut ctx).unwrap();
            q.to_bytes(&group, PointConversionForm::UNCOMPRESSED, &mut ctx)
                .unwrap()
        })
    });
    // aws-lc-rs computes the public key of a bare private key only for ECDH
    // (`agreement::PrivateKey`), when it constructs one.
    assert_eq!(
        agreement::PrivateKey::from_private_key(&ECDH_P384, &d)
            .unwrap()
            .compute_public_key()
            .unwrap()
            .as_ref(),
        PrivateKey::<P384>::from_bytes(&d)
            .public_key()
            .unwrap()
            .as_bytes()
    );
    g.bench(BenchmarkId::new(AWS_LC, 97), |b| {
        b.iter(|| {
            agreement::PrivateKey::from_private_key(&ECDH_P384, black_box(&d))
                .unwrap()
                .compute_public_key()
                .unwrap()
        })
    });
    g.finish();
    #[cfg(target_arch = "x86_64")]
    {
        for w in [
            "mul_chain", "mul_indep", "sqr_chain", "sqr_indep",
            "mul_chain_adx", "mul_indep_adx", "sqr_chain_adx", "sqr_indep_adx", "select", "cal_add",
        ] {
            let mut g = c.benchmark_group(format!("p384_micro_{w}"));
            g.bench(BenchmarkId::new(VG, 1000), |b| {
                b.iter(|| verified_garbage::bench_micro::run(black_box(w), if w == "select" || w == "cal_add" { 1000 } else { 500 }))
            });
            g.finish();
        }
    }
}

/// Signing and verifying with the hash function `H`, named `name`, which
/// OpenSSL calls `md`, with the private key `d`; in aws-lc-rs, signing with
/// `aws_lc_sign` (`r ‖ s`, as the verified code does) if it signs with this
/// curve and hash, and verifying the DER signature OpenSSL verifies with
/// `aws_lc_verify`.
#[cfg(any(
    target_arch = "x86_64",
    target_arch = "x86",
    target_arch = "aarch64",
    target_arch = "arm",
    all(target_arch = "powerpc64", target_endian = "little"),
    target_arch = "riscv64"
))]
fn hash<H: verified_garbage::ec::SignatureHash<verified_garbage::ec::P384>>(
    c: &mut Criterion,
    name: &str,
    md: openssl::hash::MessageDigest,
    aws_lc_sign: Option<&'static aws_lc_rs::signature::EcdsaSigningAlgorithm>,
    aws_lc_verify: &'static aws_lc_rs::signature::EcdsaVerificationAlgorithm,
    d: &[u8; 48],
) {
    use std::hint::black_box;

    use aws_lc_rs::rand::SystemRandom;
    use aws_lc_rs::signature::{EcdsaKeyPair, UnparsedPublicKey};
    use criterion::BenchmarkId;
    use openssl::bn::{BigNum, BigNumContext};
    use openssl::ec::{EcGroup, EcKey, EcPoint};
    use openssl::ecdsa::EcdsaSig;
    use openssl::nid::Nid;
    use openssl::pkey::PKey;
    use openssl::sign::{Signer, Verifier};
    use verified_garbage::ec::{P384, PrivateKey};

    use crate::{AWS_LC, BenchDyn, OPENSSL, SIZES, VG};

    let key = PrivateKey::<P384>::from_bytes(d);
    let group = EcGroup::from_curve_name(Nid::SECP384R1).unwrap();
    let mut ctx = BigNumContext::new().unwrap();
    let d_bn = BigNum::from_slice(d).unwrap();
    let mut public = EcPoint::new(&group).unwrap();
    public.mul_generator2(&group, &d_bn, &mut ctx).unwrap();
    let openssl_key =
        PKey::from_ec_key(EcKey::from_private_components(&group, &d_bn, &public).unwrap()).unwrap();
    let verifying_key = key.public_key().unwrap();
    let q = *verifying_key.as_bytes();
    let aws_lc_key =
        aws_lc_sign.map(|alg| EcdsaKeyPair::from_private_key_and_public_key(alg, d, &q).unwrap());
    // Ignored: aws-lc-rs draws `k` from AWS-LC's own generator.
    let rng = SystemRandom::new();

    let mut g = c.benchmark_group(format!("ecdsa_p384_{name}_sign"));
    for size in SIZES {
        let message = vec![0x5a; size];
        g.bench(BenchmarkId::new(VG, size), |b| {
            b.iter(|| key.sign::<H>(black_box(&message)).unwrap())
        });
        g.bench(BenchmarkId::new(OPENSSL, size), |b| {
            b.iter(|| {
                Signer::new(md, &openssl_key)
                    .unwrap()
                    .sign_oneshot_to_vec(black_box(&message))
                    .unwrap()
            })
        });
        if let Some(aws_lc_key) = &aws_lc_key {
            let sig = aws_lc_key.sign(&rng, &message).unwrap();
            verifying_key
                .verify::<H>(&message, sig.as_ref().try_into().unwrap())
                .unwrap();
            g.bench(BenchmarkId::new(AWS_LC, size), |b| {
                b.iter(|| aws_lc_key.sign(&rng, black_box(&message)).unwrap())
            });
        }
    }
    g.finish();

    let mut g = c.benchmark_group(format!("ecdsa_p384_{name}_verify"));
    for size in SIZES {
        let message = vec![0x5a; size];
        let sig = key.sign::<H>(&message).unwrap();
        let der = EcdsaSig::from_private_components(
            BigNum::from_slice(&sig[..48]).unwrap(),
            BigNum::from_slice(&sig[48..]).unwrap(),
        )
        .unwrap()
        .to_der()
        .unwrap();
        g.bench(BenchmarkId::new(VG, size), |b| {
            b.iter(|| {
                verifying_key
                    .verify::<H>(black_box(&message), &sig)
                    .unwrap()
            })
        });
        g.bench(BenchmarkId::new(OPENSSL, size), |b| {
            b.iter(|| {
                let point = EcPoint::from_bytes(&group, black_box(&q), &mut ctx).unwrap();
                let ec = EcKey::from_public_key(&group, &point).unwrap();
                ec.check_key().unwrap();
                let pkey = PKey::from_ec_key(ec).unwrap();
                let mut verifier = Verifier::new(md, &pkey).unwrap();
                assert!(verifier.verify_oneshot(&der, black_box(&message)).unwrap());
            })
        });
        UnparsedPublicKey::new(aws_lc_verify, &q)
            .verify(&message, &der)
            .unwrap();
        g.bench(BenchmarkId::new(AWS_LC, size), |b| {
            b.iter(|| {
                UnparsedPublicKey::new(aws_lc_verify, black_box(&q))
                    .verify(black_box(&message), &der)
                    .unwrap()
            })
        });
    }
    g.finish();
}

#[cfg(not(any(
    target_arch = "x86_64",
    target_arch = "x86",
    target_arch = "aarch64",
    target_arch = "arm",
    all(target_arch = "powerpc64", target_endian = "little"),
    target_arch = "riscv64"
)))]
pub fn bench(_: &mut Criterion) {}
