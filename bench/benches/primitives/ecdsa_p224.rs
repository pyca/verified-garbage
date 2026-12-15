//! ECDSA over P-224 with SHA-224, and P-224 public keys, beside OpenSSL.

use criterion::Criterion;

/// The module `ecdsa_p224`, the tables of functions (`fn_tables`), the
/// curve's arithmetic (`ec_p224`), and the HMAC and hash functions it
/// signs with through their tables (their generated modules).
pub const USES: &[&str] = &[
    "ecdsa_p224",
    "fn_tables",
    "ec_p224",
    "hmac_sha224",
    "sha256",
];

/// For each hash function, signing a message: deterministically (RFC 6979),
/// and in OpenSSL with a random `k` (its default); and verifying a
/// signature, with the public key decoded and checked in each verification,
/// as the verified code does.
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

    use criterion::BenchmarkId;
    use openssl::bn::{BigNum, BigNumContext};
    use openssl::ec::{EcGroup, EcPoint, PointConversionForm};
    use openssl::hash::MessageDigest;
    use openssl::nid::Nid;
    use verified_garbage::ec::{P224, PrivateKey};
    use verified_garbage::hashes::sha224::Sha224;

    use crate::{BenchDyn, OPENSSL, VG};

    let d = [0x42; 28];
    hash::<Sha224>(c, "sha224", MessageDigest::sha224(), &d);

    // The public key of a private key, uncompressed: in OpenSSL, `[d]G` and
    // its encoding. The ids' size is the bytes of the public key.
    let group = EcGroup::from_curve_name(Nid::SECP224R1).unwrap();
    let mut ctx = BigNumContext::new().unwrap();
    let mut g = c.benchmark_group("ec_p224_public_key");
    g.bench(BenchmarkId::new(VG, 57), |b| {
        b.iter(|| {
            PrivateKey::<P224>::from_bytes(black_box(&d))
                .public_key()
                .unwrap()
        })
    });
    g.bench(BenchmarkId::new(OPENSSL, 57), |b| {
        b.iter(|| {
            let d = BigNum::from_slice(black_box(&d)).unwrap();
            let mut q = EcPoint::new(&group).unwrap();
            q.mul_generator2(&group, &d, &mut ctx).unwrap();
            q.to_bytes(&group, PointConversionForm::UNCOMPRESSED, &mut ctx)
                .unwrap()
        })
    });
    g.finish();
}

/// Signing and verifying with the hash function `H`, named `name`, which
/// OpenSSL calls `md`, with the private key `d`.
#[cfg(any(
    target_arch = "x86_64",
    target_arch = "x86",
    target_arch = "aarch64",
    target_arch = "arm",
    all(target_arch = "powerpc64", target_endian = "little"),
    target_arch = "riscv64"
))]
fn hash<H: verified_garbage::ec::SignatureHash<verified_garbage::ec::P224>>(
    c: &mut Criterion,
    name: &str,
    md: openssl::hash::MessageDigest,
    d: &[u8; 28],
) {
    use std::hint::black_box;

    use criterion::BenchmarkId;
    use openssl::bn::{BigNum, BigNumContext};
    use openssl::ec::{EcGroup, EcKey, EcPoint};
    use openssl::ecdsa::EcdsaSig;
    use openssl::nid::Nid;
    use openssl::pkey::PKey;
    use openssl::sign::{Signer, Verifier};
    use verified_garbage::ec::{P224, PrivateKey};

    use crate::{BenchDyn, OPENSSL, SIZES, VG};

    let key = PrivateKey::<P224>::from_bytes(d);
    let group = EcGroup::from_curve_name(Nid::SECP224R1).unwrap();
    let mut ctx = BigNumContext::new().unwrap();
    let d_bn = BigNum::from_slice(d).unwrap();
    let mut public = EcPoint::new(&group).unwrap();
    public.mul_generator2(&group, &d_bn, &mut ctx).unwrap();
    let openssl_key =
        PKey::from_ec_key(EcKey::from_private_components(&group, &d_bn, &public).unwrap()).unwrap();

    let mut g = c.benchmark_group(format!("ecdsa_p224_{name}_sign"));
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
    }
    g.finish();

    let verifying_key = key.public_key().unwrap();
    let q = *verifying_key.as_bytes();
    // BENCH ONLY: signing a digest with an existing key, the shortest call
    // that reaches the signing function (as ecdsa_brainpoolp224r1.rs's).
    let digest = H::digest(&[0x5a; 32]);
    let mut g = c.benchmark_group(format!("ecdsa_p224_{name}_sign_prehashed"));
    g.bench(BenchmarkId::new(VG, H::OUTPUT_SIZE), |b| {
        b.iter(|| key.sign_prehashed::<H>(black_box(&digest)).unwrap())
    });
    g.finish();

    let mut g = c.benchmark_group(format!("ecdsa_p224_{name}_verify"));
    for size in SIZES {
        let message = vec![0x5a; size];
        let sig = key.sign::<H>(&message).unwrap();
        let der = EcdsaSig::from_private_components(
            BigNum::from_slice(&sig[..28]).unwrap(),
            BigNum::from_slice(&sig[28..]).unwrap(),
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
