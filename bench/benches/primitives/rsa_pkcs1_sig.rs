//! RSASSA-PKCS1-v1_5 of a SHA-256 hash value: signing (with a loaded key,
//! and with a key loaded for one signature), verifying and recovering the
//! hash value, beside OpenSSL and (signing and verifying) aws-lc-rs.

use criterion::Criterion;

pub const USES: &[&str] = &["rsa_pkcs1_sig", "rsa"];

/// Moduli of 2048, 3072 and 4096 bits with the exponent 65537; the ids'
/// size is the modulus' bytes. Each library loads the key once, outside the
/// measurements, and is given the hash value (OpenSSL through `EVP_PKEY_sign`,
/// `EVP_PKEY_verify` and `EVP_PKEY_verify_recover` with PKCS #1 v1.5 padding
/// and SHA-256 set, with its default blinding when signing; aws-lc-rs
/// through `KeyPair::sign_digest` and `ParsedPublicKey::verify_digest_sig`,
/// which set up an `EVP_PKEY_CTX` in every operation, from a key loaded from
/// its components). aws-lc-rs has no recovery of the hash value.
#[cfg(any(
    target_arch = "x86_64",
    target_arch = "x86",
    target_arch = "aarch64",
    target_arch = "arm",
    target_arch = "powerpc64",
    target_arch = "riscv64"
))]
pub fn bench(c: &mut Criterion) {
    use std::hint::black_box;

    use aws_lc_rs::digest::{Digest, SHA256};
    use aws_lc_rs::rsa::KeyPairComponents;
    use aws_lc_rs::signature::{
        RSA_PKCS1_2048_8192_SHA256, RSA_PKCS1_SHA256, RsaKeyPair, RsaPublicKeyComponents,
    };
    use criterion::BenchmarkId;
    use openssl::bn::BigNum;
    use openssl::md::Md;
    use openssl::pkey::PKey;
    use openssl::pkey_ctx::PkeyCtx;
    use openssl::rsa::{Padding, Rsa};
    use verified_garbage::rsa::pkcs1_sig::Hash;
    use verified_garbage::rsa::{BigUint, PrivateKey, PublicKey};

    use crate::{AWS_LC, BenchDyn, OPENSSL, VG};

    let digest = [0x42; 32];
    let keys: Vec<_> = [2048, 3072, 4096]
        .into_iter()
        .map(|bits| {
            let key = Rsa::generate(bits).unwrap();
            let vg_private = PrivateKey::from_crt(
                BigUint::from_be_bytes(&key.n().to_vec()),
                BigUint::from_be_bytes(&key.e().to_vec()),
                BigUint::from_be_bytes(&key.d().to_vec()),
                BigUint::from_be_bytes(&key.p().unwrap().to_vec()),
                BigUint::from_be_bytes(&key.q().unwrap().to_vec()),
                BigUint::from_be_bytes(&key.dmp1().unwrap().to_vec()),
                BigUint::from_be_bytes(&key.dmq1().unwrap().to_vec()),
                BigUint::from_be_bytes(&key.iqmp().unwrap().to_vec()),
            )
            .unwrap();
            let vg_public = PublicKey::new(
                BigUint::from_be_bytes(&key.n().to_vec()),
                BigUint::from_be_bytes(&key.e().to_vec()),
            )
            .unwrap();
            let sig = vg_private.sign_pkcs1v15(&digest, Hash::Sha256).unwrap();
            let (n, e) = (key.n().to_vec(), key.e().to_vec());
            let aws_private = RsaKeyPair::from_components(&KeyPairComponents {
                public_key: RsaPublicKeyComponents { n: &n, e: &e },
                d: key.d().to_vec(),
                p: key.p().unwrap().to_vec(),
                q: key.q().unwrap().to_vec(),
                dP: key.dmp1().unwrap().to_vec(),
                dQ: key.dmq1().unwrap().to_vec(),
                qInv: key.iqmp().unwrap().to_vec(),
            })
            .unwrap();
            let aws_public = RsaPublicKeyComponents { n: &n, e: &e }
                .to_parsed_public_key(&RSA_PKCS1_2048_8192_SHA256)
                .unwrap();
            (
                PKey::from_rsa(key).unwrap(),
                vg_private,
                vg_public,
                sig,
                aws_private,
                aws_public,
            )
        })
        .collect();
    let ctx = |pkey: &PKey<openssl::pkey::Private>, init: fn(&mut PkeyCtx<_>)| {
        let mut ctx = PkeyCtx::new(pkey).unwrap();
        init(&mut ctx);
        ctx.set_rsa_padding(Padding::PKCS1).unwrap();
        ctx.set_signature_md(Md::sha256()).unwrap();
        ctx
    };

    let mut g = c.benchmark_group("rsa_pkcs1_sign");
    for (pkey, vg_private, _, sig, aws_private, _) in &keys {
        let k = sig.len();
        g.bench(BenchmarkId::new(VG, k), |b| {
            b.iter(|| {
                black_box(vg_private)
                    .sign_pkcs1v15(black_box(&digest), Hash::Sha256)
                    .unwrap()
            })
        });
        let mut c = ctx(pkey, |c| c.sign_init().unwrap());
        let mut out = vec![0; k];
        g.bench(BenchmarkId::new(OPENSSL, k), |b| {
            b.iter(|| c.sign(black_box(&digest), Some(&mut out)).unwrap())
        });
        let aws_sign = |digest: &[u8], out: &mut [u8]| {
            let digest = Digest::import_less_safe(digest, &SHA256).unwrap();
            aws_private
                .sign_digest(&RSA_PKCS1_SHA256, &digest, out)
                .unwrap()
        };
        aws_sign(&digest, &mut out);
        assert_eq!(out, *sig);
        g.bench(BenchmarkId::new(AWS_LC, k), |b| {
            b.iter(|| aws_sign(black_box(&digest), &mut out))
        });
    }
    g.finish();

    // BENCH ONLY: calls refused before the private-key operation.
    {
        use verified_garbage::rsa::{oaep, pkcs1_enc, pss};
        let small = Rsa::generate(512).unwrap();
        let part = |b: &openssl::bn::BigNumRef| b.to_vec();
        let small = PrivateKey::from_crt(
            BigUint::from_be_bytes(&part(small.n())),
            BigUint::from_be_bytes(&part(small.e())),
            BigUint::from_be_bytes(&part(small.d())),
            BigUint::from_be_bytes(&part(small.p().unwrap())),
            BigUint::from_be_bytes(&part(small.q().unwrap())),
            BigUint::from_be_bytes(&part(small.dmp1().unwrap())),
            BigUint::from_be_bytes(&part(small.dmq1().unwrap())),
            BigUint::from_be_bytes(&part(small.iqmp().unwrap())),
        )
        .unwrap();
        let (key, k) = (&keys[0].1, keys[0].3.len());
        let over = vec![0xff; k];
        let mut g = c.benchmark_group("rsa_reject");
        // The modulus is too short for SHA-512's DigestInfo.
        assert!(small.sign_pkcs1v15(&[7; 64], Hash::Sha512).is_err());
        g.bench(BenchmarkId::new(VG, "sign_pkcs1v15"), |b| {
            b.iter(|| black_box(&small).sign_pkcs1v15(black_box(&[7; 64]), Hash::Sha512).is_err())
        });
        // The salt leaves no room for the hash.
        let h = pss::Hash::Sha256;
        assert!(matches!(
            key.sign_pss(&[7; 32], h, h, k),
            Err(pss::Error::SaltTooLong)
        ));
        g.bench(BenchmarkId::new(VG, "sign_pss"), |b| {
            b.iter(|| black_box(key).sign_pss(black_box(&[7; 32]), h, h, k).is_err())
        });
        // Ciphertexts not below the modulus.
        assert!(matches!(
            key.decrypt_pkcs1v15(&over),
            Err(pkcs1_enc::Error::InputOutOfRange)
        ));
        g.bench(BenchmarkId::new(VG, "decrypt_pkcs1v15"), |b| {
            b.iter(|| black_box(key).decrypt_pkcs1v15(black_box(&over)).is_err())
        });
        let h = oaep::Hash::Sha256;
        assert!(matches!(
            key.decrypt_oaep(&over, h, h, b""),
            Err(oaep::Error::Decryption)
        ));
        g.bench(BenchmarkId::new(VG, "decrypt_oaep"), |b| {
            b.iter(|| black_box(key).decrypt_oaep(black_box(&over), h, h, b"").is_err())
        });
        g.finish();
    }

    let mut g = c.benchmark_group("rsa_pkcs1_sign_once");
    // The same signatures, each made with a key loaded from its components
    // in the measurement, as a key used once is: the key's check and setup
    // are counted.
    for (pkey, _, _, sig, _, _) in &keys {
        let k = sig.len();
        let rsa = pkey.rsa().unwrap();
        let v: Vec<Vec<u8>> = [
            rsa.n(),
            rsa.e(),
            rsa.d(),
            rsa.p().unwrap(),
            rsa.q().unwrap(),
            rsa.dmp1().unwrap(),
            rsa.dmq1().unwrap(),
            rsa.iqmp().unwrap(),
        ]
        .iter()
        .map(|x| x.to_vec())
        .collect();
        g.bench(BenchmarkId::new(VG, k), |b| {
            b.iter(|| {
                let v = black_box(&v);
                let key = PrivateKey::from_crt(
                    BigUint::from_be_bytes(&v[0]),
                    BigUint::from_be_bytes(&v[1]),
                    BigUint::from_be_bytes(&v[2]),
                    BigUint::from_be_bytes(&v[3]),
                    BigUint::from_be_bytes(&v[4]),
                    BigUint::from_be_bytes(&v[5]),
                    BigUint::from_be_bytes(&v[6]),
                    BigUint::from_be_bytes(&v[7]),
                )
                .unwrap();
                key.sign_pkcs1v15(black_box(&digest), Hash::Sha256).unwrap()
            })
        });
        let mut out = vec![0; k];
        g.bench(BenchmarkId::new(OPENSSL, k), |b| {
            b.iter(|| {
                let v = black_box(&v);
                let bn = |i: usize| BigNum::from_slice(&v[i]).unwrap();
                let key = Rsa::from_private_components(
                    bn(0),
                    bn(1),
                    bn(2),
                    bn(3),
                    bn(4),
                    bn(5),
                    bn(6),
                    bn(7),
                )
                .unwrap();
                let pkey = PKey::from_rsa(key).unwrap();
                let mut c = ctx(&pkey, |c| c.sign_init().unwrap());
                c.sign(black_box(&digest), Some(&mut out)).unwrap()
            })
        });
        g.bench(BenchmarkId::new(AWS_LC, k), |b| {
            b.iter(|| {
                let v = black_box(&v);
                let key = RsaKeyPair::from_components(&KeyPairComponents {
                    public_key: RsaPublicKeyComponents { n: &v[0], e: &v[1] },
                    d: &v[2][..],
                    p: &v[3][..],
                    q: &v[4][..],
                    dP: &v[5][..],
                    dQ: &v[6][..],
                    qInv: &v[7][..],
                })
                .unwrap();
                let digest = Digest::import_less_safe(black_box(&digest), &SHA256).unwrap();
                key.sign_digest(&RSA_PKCS1_SHA256, &digest, &mut out)
                    .unwrap()
            })
        });
    }
    g.finish();

    let mut g = c.benchmark_group("rsa_pkcs1_verify");
    for (pkey, _, vg_public, sig, _, aws_public) in &keys {
        let k = sig.len();
        g.bench(BenchmarkId::new(VG, k), |b| {
            b.iter(|| {
                black_box(vg_public)
                    .verify_pkcs1v15(black_box(sig), &digest, Hash::Sha256)
                    .unwrap()
            })
        });
        let mut c = ctx(pkey, |c| c.verify_init().unwrap());
        g.bench(BenchmarkId::new(OPENSSL, k), |b| {
            b.iter(|| assert!(c.verify(black_box(&digest), black_box(sig)).unwrap()))
        });
        g.bench(BenchmarkId::new(AWS_LC, k), |b| {
            b.iter(|| {
                let digest = Digest::import_less_safe(black_box(&digest), &SHA256).unwrap();
                black_box(aws_public)
                    .verify_digest_sig(&digest, black_box(sig))
                    .unwrap()
            })
        });
    }
    g.finish();

    let mut g = c.benchmark_group("rsa_pkcs1_verify_once");
    // The same signatures, each verified with a key loaded from `(n, e)` in
    // the measurement, as a TLS client verifies a certificate's signature
    // with the key it has just parsed: the key's setup is counted.
    for (pkey, _, _, sig, _, _) in &keys {
        let k = sig.len();
        let rsa = pkey.rsa().unwrap();
        let (n, e) = (rsa.n().to_vec(), rsa.e().to_vec());
        g.bench(BenchmarkId::new(VG, k), |b| {
            b.iter(|| {
                let key = PublicKey::new(
                    BigUint::from_be_bytes(black_box(&n)),
                    BigUint::from_be_bytes(black_box(&e)),
                )
                .unwrap();
                key.verify_pkcs1v15(black_box(sig), &digest, Hash::Sha256)
                    .unwrap()
            })
        });
        g.bench(BenchmarkId::new(OPENSSL, k), |b| {
            b.iter(|| {
                let key = Rsa::from_public_components(
                    BigNum::from_slice(black_box(&n)).unwrap(),
                    BigNum::from_slice(black_box(&e)).unwrap(),
                )
                .unwrap();
                let pkey = PKey::from_rsa(key).unwrap();
                let mut c = PkeyCtx::new(&pkey).unwrap();
                c.verify_init().unwrap();
                c.set_rsa_padding(Padding::PKCS1).unwrap();
                c.set_signature_md(Md::sha256()).unwrap();
                assert!(c.verify(black_box(&digest), black_box(sig)).unwrap())
            })
        });
        g.bench(BenchmarkId::new(AWS_LC, k), |b| {
            b.iter(|| {
                let key = RsaPublicKeyComponents {
                    n: black_box(&n),
                    e: black_box(&e),
                }
                .to_parsed_public_key(&RSA_PKCS1_2048_8192_SHA256)
                .unwrap();
                let digest = Digest::import_less_safe(black_box(&digest), &SHA256).unwrap();
                key.verify_digest_sig(&digest, black_box(sig)).unwrap()
            })
        });
    }
    g.finish();

    let mut g = c.benchmark_group("rsa_pkcs1_recover");
    for (pkey, _, vg_public, sig, _, _) in &keys {
        let k = sig.len();
        g.bench(BenchmarkId::new(VG, k), |b| {
            b.iter(|| {
                black_box(vg_public)
                    .recover_pkcs1v15(black_box(sig), Hash::Sha256)
                    .unwrap()
            })
        });
        let mut c = ctx(pkey, |c| c.verify_recover_init().unwrap());
        let mut out = vec![0; k];
        g.bench(BenchmarkId::new(OPENSSL, k), |b| {
            b.iter(|| c.verify_recover(black_box(sig), Some(&mut out)).unwrap())
        });
    }
    g.finish();

    // Exercise the public operation's ADX fallback even when IFMA is available:
    // unsupported IFMA modulus widths, and odd exponents other than 65537.
    for (exponent, sizes) in [
        (65537, &[1024, 1536][..]),
        (3, &[2048, 3072, 4096][..]),
        (17, &[2048][..]),
    ] {
        let mut g = c.benchmark_group(format!("rsa_pkcs1_recover_fallback_e{exponent}"));
        for &bits in sizes {
            let key = Rsa::generate_with_e(bits, &BigNum::from_u32(exponent).unwrap()).unwrap();
            let public = PublicKey::new(
                BigUint::from_be_bytes(&key.n().to_vec()),
                BigUint::from_be_bytes(&key.e().to_vec()),
            )
            .unwrap();
            let pkey = PKey::from_rsa(key).unwrap();
            let mut signer = ctx(&pkey, |c| c.sign_init().unwrap());
            let mut sig = vec![0; (bits / 8) as usize];
            signer.sign(&digest, Some(&mut sig)).unwrap();
            assert_eq!(public.recover_pkcs1v15(&sig, Hash::Sha256).unwrap(), digest);
            g.bench(BenchmarkId::new(VG, sig.len()), |b| {
                b.iter(|| {
                    black_box(&public)
                        .recover_pkcs1v15(black_box(&sig), Hash::Sha256)
                        .unwrap()
                })
            });
        }
        g.finish();
    }
}

#[cfg(not(any(
    target_arch = "x86_64",
    target_arch = "x86",
    target_arch = "aarch64",
    target_arch = "arm",
    target_arch = "powerpc64",
    target_arch = "riscv64"
)))]
pub fn bench(_: &mut Criterion) {}
