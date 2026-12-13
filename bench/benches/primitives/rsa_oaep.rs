//! RSAES-OAEP encryption and decryption of a 32-byte message with an empty
//! label, with each hash function and MGF1 over itself and over SHA-1:
//! every such pair with a 2048-bit modulus, and SHA-256 with MGF1 over
//! SHA-256 with 3072- and 4096-bit moduli too; beside OpenSSL and, for the
//! pairs it has (SHA-1, SHA-256, SHA-384 and SHA-512, each with MGF1 over
//! itself), aws-lc-rs.

use criterion::Criterion;

pub const USES: &[&str] = &[
    "rsa_oaep",
    "fn_tables",
    "rsa",
    "sha1",
    "sha224",
    "sha256",
    "sha384",
    "sha512",
    "sha512_224",
    "sha512_256",
];

#[cfg(any(
    target_arch = "x86",
    target_arch = "x86_64",
    target_arch = "aarch64",
    target_arch = "arm",
    target_arch = "powerpc64",
    target_arch = "riscv64"
))]
pub fn bench(c: &mut Criterion) {
    use std::cell::{OnceCell, RefCell};
    use std::hint::black_box;

    use aws_lc_rs::rsa::{
        OAEP_SHA1_MGF1SHA1, OAEP_SHA256_MGF1SHA256, OAEP_SHA384_MGF1SHA384, OAEP_SHA512_MGF1SHA512,
        OaepPrivateDecryptingKey, OaepPublicEncryptingKey, PrivateDecryptingKey,
        PublicEncryptingKey, PublicKeyComponents,
    };
    use criterion::BenchmarkId;
    use openssl::bn::BigNum;
    use openssl::encrypt::{Decrypter, Encrypter};
    use openssl::hash::MessageDigest;
    use openssl::pkey::PKey;
    use openssl::rsa::{Padding, Rsa};
    use verified_garbage::rsa::oaep::Hash;
    use verified_garbage::rsa::{BigUint, PrivateKey, PublicKey};

    use crate::{AWS_LC, BenchDyn, OPENSSL, VG};

    // Each supported hash function, by the name its modules have and
    // OpenSSL's, and aws-lc-rs's algorithm with MGF1 over the same hash, if
    // it has one.
    let hashes = [
        ("sha1", Hash::Sha1, "SHA1", Some(&OAEP_SHA1_MGF1SHA1)),
        ("sha224", Hash::Sha224, "SHA224", None),
        (
            "sha256",
            Hash::Sha256,
            "SHA256",
            Some(&OAEP_SHA256_MGF1SHA256),
        ),
        (
            "sha384",
            Hash::Sha384,
            "SHA384",
            Some(&OAEP_SHA384_MGF1SHA384),
        ),
        (
            "sha512",
            Hash::Sha512,
            "SHA512",
            Some(&OAEP_SHA512_MGF1SHA512),
        ),
        ("sha512_224", Hash::Sha512_224, "SHA512-224", None),
        ("sha512_256", Hash::Sha512_256, "SHA512-256", None),
    ];
    // Moduli of 2048, 3072 and 4096 bits with the exponent 65537, generated
    // once; the ids' size is the modulus' bytes. Each library loads the key
    // once, outside the measurements. Each draws a fresh seed per
    // encryption.
    // aws-lc-rs sets up its `EVP_PKEY_CTX` in every operation, where OpenSSL
    // reuses one.
    // Each size's key, and each benchmark's state, are set up when the first
    // benchmark using them runs, outside the measurement (before `iter`), and
    // only if one does (as in `rsa.rs`).
    let keys = [2048u32, 3072, 4096].map(|bits| (bits, OnceCell::new()));
    let key = |i: usize| {
        let (bits, cell) = &keys[i];
        cell.get_or_init(|| {
            let key = Rsa::generate(*bits).unwrap();
            assert_eq!(key.n().to_vec().len(), *bits as usize / 8);
            key
        })
    };
    let msg = [0x42u8; 32];
    // Every hash function with MGF1 over itself and over SHA-1 (the pairs in
    // use; `rsa_oaep` supports MGF1 over any of them), in the groups `rsa_oaep_<H>_mgf1_<G>_encrypt`
    // and `_decrypt`.
    let pairs = hashes.iter().flat_map(|h| {
        [h, &hashes[0]]
            .into_iter()
            .take(if h.0 == "sha1" { 1 } else { 2 })
            .map(move |g| (h, g))
    });
    for ((h_name, h, h_md, aws_lc), (g_name, g, g_md, _)) in pairs {
        let aws_lc = if h_name == g_name { *aws_lc } else { None };
        let (h_md, g_md) = (
            MessageDigest::from_name(h_md).unwrap(),
            MessageDigest::from_name(g_md).unwrap(),
        );
        let sizes = if *h_name == "sha256" && *g_name == "sha256" {
            3
        } else {
            1
        };
        let name = format!("rsa_oaep_{h_name}_mgf1_{g_name}");

        let mut group = c.benchmark_group(format!("{name}_encrypt"));
        for (i, (bits, _)) in keys.iter().enumerate().take(sizes) {
            let k = *bits as usize / 8;
            let public = OnceCell::new();
            let public = || {
                public.get_or_init(|| {
                    let key = key(i);
                    let (n, e) = (key.n().to_vec(), key.e().to_vec());
                    let vg_key =
                        PublicKey::new(BigUint::from_be_bytes(&n), BigUint::from_be_bytes(&e))
                            .unwrap();
                    let openssl_key = PKey::from_rsa(
                        Rsa::from_public_components(
                            BigNum::from_slice(&n).unwrap(),
                            BigNum::from_slice(&e).unwrap(),
                        )
                        .unwrap(),
                    )
                    .unwrap();
                    (n, e, vg_key, openssl_key)
                })
            };
            let out = RefCell::new(vec![0; k]);
            group.bench(BenchmarkId::new(VG, k), |b| {
                let (_, _, vg_key, _) = public();
                b.iter(|| {
                    black_box(vg_key)
                        .encrypt_oaep(black_box(&msg), *h, *g, b"")
                        .unwrap()
                })
            });
            let enc = OnceCell::new();
            group.bench(BenchmarkId::new(OPENSSL, k), |b| {
                let enc = enc.get_or_init(|| {
                    let mut enc = Encrypter::new(&public().3).unwrap();
                    enc.set_rsa_padding(Padding::PKCS1_OAEP).unwrap();
                    enc.set_rsa_oaep_md(h_md).unwrap();
                    enc.set_rsa_mgf1_md(g_md).unwrap();
                    enc
                });
                let mut out = out.borrow_mut();
                b.iter(|| black_box(enc).encrypt(black_box(&msg), &mut out).unwrap())
            });
            if let Some(alg) = aws_lc {
                let aws = OnceCell::new();
                group.bench(BenchmarkId::new(AWS_LC, k), |b| {
                    let mut out = out.borrow_mut();
                    let aws_key = aws.get_or_init(|| {
                        let (n, e, ..) = public();
                        let key = key(i);
                        let public: PublicEncryptingKey =
                            PublicKeyComponents { n, e }.try_into().unwrap();
                        let aws_key = OaepPublicEncryptingKey::new(public).unwrap();
                        // verified-garbage decrypts aws-lc-rs's ciphertext.
                        let ct = aws_key.encrypt(alg, &msg, &mut out, None).unwrap();
                        let vg_private = PrivateKey::from_crt(
                            BigUint::from_be_bytes(n),
                            BigUint::from_be_bytes(e),
                            BigUint::from_be_bytes(&key.d().to_vec()),
                            BigUint::from_be_bytes(&key.p().unwrap().to_vec()),
                            BigUint::from_be_bytes(&key.q().unwrap().to_vec()),
                            BigUint::from_be_bytes(&key.dmp1().unwrap().to_vec()),
                            BigUint::from_be_bytes(&key.dmq1().unwrap().to_vec()),
                            BigUint::from_be_bytes(&key.iqmp().unwrap().to_vec()),
                        )
                        .unwrap();
                        assert_eq!(vg_private.decrypt_oaep(ct, *h, *g, b"").unwrap(), msg);
                        aws_key
                    });
                    b.iter(|| {
                        black_box(aws_key)
                            .encrypt(alg, black_box(&msg), &mut out, None)
                            .unwrap()
                            .len()
                    })
                });
            }
        }
        group.finish();

        // The same sizes, each library holding the private key in the CRT
        // form (OpenSSL with its default blinding), decrypting a valid
        // ciphertext.
        let mut group = c.benchmark_group(format!("{name}_decrypt"));
        for (i, (bits, _)) in keys.iter().enumerate().take(sizes) {
            let k = *bits as usize / 8;
            let private = OnceCell::new();
            let private = || {
                private.get_or_init(|| {
                    let key = key(i);
                    let (n, e) = (key.n().to_vec(), key.e().to_vec());
                    let vg_key = PrivateKey::from_crt(
                        BigUint::from_be_bytes(&n),
                        BigUint::from_be_bytes(&e),
                        BigUint::from_be_bytes(&key.d().to_vec()),
                        BigUint::from_be_bytes(&key.p().unwrap().to_vec()),
                        BigUint::from_be_bytes(&key.q().unwrap().to_vec()),
                        BigUint::from_be_bytes(&key.dmp1().unwrap().to_vec()),
                        BigUint::from_be_bytes(&key.dmq1().unwrap().to_vec()),
                        BigUint::from_be_bytes(&key.iqmp().unwrap().to_vec()),
                    )
                    .unwrap();
                    let pkey = PKey::from_rsa(key.clone()).unwrap();
                    let ct = PublicKey::new(BigUint::from_be_bytes(&n), BigUint::from_be_bytes(&e))
                        .unwrap()
                        .encrypt_oaep(&msg, *h, *g, b"")
                        .unwrap();
                    (vg_key, pkey, ct)
                })
            };
            let out = RefCell::new(vec![0; k]);
            group.bench(BenchmarkId::new(VG, k), |b| {
                let (vg_key, _, ct) = private();
                b.iter(|| {
                    black_box(vg_key)
                        .decrypt_oaep(black_box(ct), *h, *g, b"")
                        .unwrap()
                })
            });
            let dec = OnceCell::new();
            group.bench(BenchmarkId::new(OPENSSL, k), |b| {
                let (_, pkey, ct) = private();
                let dec = dec.get_or_init(|| {
                    let mut dec = Decrypter::new(pkey).unwrap();
                    dec.set_rsa_padding(Padding::PKCS1_OAEP).unwrap();
                    dec.set_rsa_oaep_md(h_md).unwrap();
                    dec.set_rsa_mgf1_md(g_md).unwrap();
                    dec
                });
                let mut out = out.borrow_mut();
                b.iter(|| black_box(dec).decrypt(black_box(ct), &mut out).unwrap())
            });
            if let Some(alg) = aws_lc {
                let aws = OnceCell::new();
                group.bench(BenchmarkId::new(AWS_LC, k), |b| {
                    let (_, pkey, ct) = private();
                    let mut out = out.borrow_mut();
                    let aws_key = aws.get_or_init(|| {
                        let aws_key = OaepPrivateDecryptingKey::new(
                            PrivateDecryptingKey::from_pkcs8(&pkey.private_key_to_pkcs8().unwrap())
                                .unwrap(),
                        )
                        .unwrap();
                        assert_eq!(aws_key.decrypt(alg, ct, &mut out, None).unwrap(), msg);
                        aws_key
                    });
                    b.iter(|| {
                        black_box(aws_key)
                            .decrypt(alg, black_box(ct), &mut out, None)
                            .unwrap()
                            .len()
                    })
                });
            }
        }
        group.finish();
    }
}

#[cfg(not(any(
    target_arch = "x86",
    target_arch = "x86_64",
    target_arch = "aarch64",
    target_arch = "arm",
    target_arch = "powerpc64",
    target_arch = "riscv64"
)))]
pub fn bench(_: &mut Criterion) {}
