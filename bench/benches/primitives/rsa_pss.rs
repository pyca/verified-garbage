//! RSASSA-PSS with each supported hash function, MGF1 over the same one and
//! a salt as long as the hash value: signing and verifying, beside OpenSSL
//! and, for SHA-256, SHA-384 and SHA-512, aws-lc-rs.

use criterion::Criterion;

/// The module `rsa_pss`, the tables of functions (`fn_tables`), the RSA
/// primitives it calls (`rsa`), and the hash
/// functions whose tables it calls (their generated modules).
pub const USES: &[&str] = &[
    "rsa_pss",
    "fn_tables",
    "rsa",
    "md5",
    "sha1",
    "sha224",
    "sha256",
    "sha384",
    "sha512",
    "sha512_224",
    "sha512_256",
];

/// Every hash function with a modulus of 2048 bits, and SHA-256 with
/// moduli of 3072 and 4096 bits too, all with the exponent 65537, in the
/// groups `rsa_pss_<H>_mgf1_<H>_sign` and `_verify`; the ids' size is the
/// modulus' bytes. Each library loads the key once, outside the
/// measurements, and is given the hash value (OpenSSL through
/// `EVP_PKEY_sign` and `EVP_PKEY_verify` with PSS padding, the hash function
/// as the hash and MGF1's hash, and a salt as long as the hash value, with
/// its default blinding when signing; aws-lc-rs through
/// `KeyPair::sign_digest` and `ParsedPublicKey::verify_digest_sig`, which set
/// up an `EVP_PKEY_CTX` in every operation and take a salt as long as the
/// hash value, from a key loaded from its components). Each draws a fresh
/// salt per signature. Signatures are randomized, so
/// aws-lc-rs and verified-garbage verify each other's.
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

    use aws_lc_rs::digest::{self, Digest};
    use aws_lc_rs::rsa::KeyPairComponents;
    use aws_lc_rs::signature::{
        self as aws_sig, ParsedPublicKey, RsaKeyPair, RsaPublicKeyComponents,
    };
    use criterion::BenchmarkId;
    use openssl::md::{Md, MdRef};
    use openssl::pkey::{PKey, Private};
    use openssl::pkey_ctx::PkeyCtx;
    use openssl::rsa::{Padding, Rsa};
    use openssl::sign::RsaPssSaltlen;
    use verified_garbage::rsa::pss::{Hash, SaltLength};
    use verified_garbage::rsa::{BigUint, PrivateKey, PublicKey};

    use crate::{AWS_LC, BenchDyn, OPENSSL, VG};

    // Each supported hash function, by the name its modules have and
    // OpenSSL's, and, if aws-lc-rs has it, its hash function, signing
    // encoding and verification parameters.
    let hashes = [
        ("md5", Hash::Md5, "MD5", None),
        ("sha1", Hash::Sha1, "SHA1", None),
        ("sha224", Hash::Sha224, "SHA224", None),
        (
            "sha256",
            Hash::Sha256,
            "SHA256",
            Some((
                &digest::SHA256,
                &aws_sig::RSA_PSS_SHA256,
                &aws_sig::RSA_PSS_2048_8192_SHA256,
            )),
        ),
        (
            "sha384",
            Hash::Sha384,
            "SHA384",
            Some((
                &digest::SHA384,
                &aws_sig::RSA_PSS_SHA384,
                &aws_sig::RSA_PSS_2048_8192_SHA384,
            )),
        ),
        (
            "sha512",
            Hash::Sha512,
            "SHA512",
            Some((
                &digest::SHA512,
                &aws_sig::RSA_PSS_SHA512,
                &aws_sig::RSA_PSS_2048_8192_SHA512,
            )),
        ),
        ("sha512_224", Hash::Sha512_224, "SHA512-224", None),
        ("sha512_256", Hash::Sha512_256, "SHA512-256", None),
    ];
    // Each size's key, and each benchmark's state, are set up when the first
    // benchmark using them runs, outside the measurement (before `iter`), and
    // only if one does (as in `rsa.rs`).
    let keys = [2048u32, 3072, 4096].map(|bits| (bits, OnceCell::new()));
    let key = |i: usize| {
        let (bits, cell) = &keys[i];
        cell.get_or_init(|| {
            let key = Rsa::generate(*bits).unwrap();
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
            let (n, e) = (key.n().to_vec(), key.e().to_vec());
            assert_eq!(n.len(), *bits as usize / 8);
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
            (
                PKey::from_rsa(key).unwrap(),
                vg_private,
                vg_public,
                aws_private,
                (n, e),
            )
        })
    };
    let ctx = |pkey: &PKey<Private>, md: &MdRef, init: fn(&mut PkeyCtx<_>)| {
        let mut ctx = PkeyCtx::new(pkey).unwrap();
        init(&mut ctx);
        ctx.set_rsa_padding(Padding::PKCS1_PSS).unwrap();
        ctx.set_signature_md(md).unwrap();
        ctx.set_rsa_mgf1_md(md).unwrap();
        ctx.set_rsa_pss_saltlen(RsaPssSaltlen::DIGEST_LENGTH)
            .unwrap();
        ctx
    };

    for (name, hash, md, aws_lc) in hashes {
        let md = Md::fetch(None, md, None).unwrap();
        let digest = vec![0x42; md.size()];
        let sizes = if name == "sha256" { 3 } else { 1 };
        // The signature verified-garbage makes with each size's key, and
        // aws-lc-rs's public key, loaded from `(n, e)` for the hash's
        // parameters.
        let signed: [OnceCell<(Vec<u8>, Option<ParsedPublicKey>)>; 3] = Default::default();
        let signed = |i: usize| {
            signed[i].get_or_init(|| {
                let (_, vg_private, .., (n, e)) = key(i);
                let sig = vg_private
                    .sign_pss(&digest, hash, hash, digest.len())
                    .unwrap();
                let aws_public = aws_lc.map(|(_, _, params)| {
                    RsaPublicKeyComponents { n, e }
                        .to_parsed_public_key(params)
                        .unwrap()
                });
                (sig, aws_public)
            })
        };

        let mut g = c.benchmark_group(format!("rsa_pss_{name}_mgf1_{name}_sign"));
        for (i, (bits, _)) in keys.iter().enumerate().take(sizes) {
            let k = *bits as usize / 8;
            g.bench(BenchmarkId::new(VG, k), |b| {
                let (_, vg_private, ..) = key(i);
                b.iter(|| {
                    black_box(vg_private)
                        .sign_pss(black_box(&digest), hash, hash, digest.len())
                        .unwrap()
                })
            });
            let out = RefCell::new(vec![0; k]);
            let openssl = OnceCell::new();
            g.bench(BenchmarkId::new(OPENSSL, k), |b| {
                let c = openssl
                    .get_or_init(|| RefCell::new(ctx(&key(i).0, &md, |c| c.sign_init().unwrap())));
                let (mut c, mut out) = (c.borrow_mut(), out.borrow_mut());
                b.iter(|| c.sign(black_box(&digest), Some(&mut out)).unwrap())
            });
            if let Some((alg, encoding, _)) = aws_lc {
                let checked = OnceCell::new();
                g.bench(BenchmarkId::new(AWS_LC, k), |b| {
                    let (_, _, vg_public, aws_private, _) = key(i);
                    let (sig, aws_public) = signed(i);
                    let aws_sign = |digest: &[u8], out: &mut [u8]| {
                        let digest = Digest::import_less_safe(digest, alg).unwrap();
                        aws_private.sign_digest(encoding, &digest, out).unwrap()
                    };
                    let mut out = out.borrow_mut();
                    // Each verifies the other's signature.
                    checked.get_or_init(|| {
                        aws_sign(&digest, &mut out);
                        let d = Digest::import_less_safe(&digest, alg).unwrap();
                        aws_public
                            .as_ref()
                            .unwrap()
                            .verify_digest_sig(&d, sig)
                            .unwrap();
                        vg_public
                            .verify_pss(&out, &digest, hash, hash, SaltLength::Len(digest.len()))
                            .unwrap();
                    });
                    b.iter(|| aws_sign(black_box(&digest), &mut out))
                });
            }
        }
        g.finish();

        let mut g = c.benchmark_group(format!("rsa_pss_{name}_mgf1_{name}_verify"));
        for (i, (bits, _)) in keys.iter().enumerate().take(sizes) {
            let k = *bits as usize / 8;
            g.bench(BenchmarkId::new(VG, k), |b| {
                let (_, _, vg_public, ..) = key(i);
                let (sig, _) = signed(i);
                b.iter(|| {
                    black_box(vg_public)
                        .verify_pss(
                            black_box(sig),
                            &digest,
                            hash,
                            hash,
                            SaltLength::Len(digest.len()),
                        )
                        .unwrap()
                })
            });
            let openssl = OnceCell::new();
            g.bench(BenchmarkId::new(OPENSSL, k), |b| {
                let (sig, _) = signed(i);
                let c = openssl.get_or_init(|| {
                    RefCell::new(ctx(&key(i).0, &md, |c| c.verify_init().unwrap()))
                });
                let mut c = c.borrow_mut();
                b.iter(|| assert!(c.verify(black_box(&digest), black_box(sig)).unwrap()))
            });
            if let Some((alg, ..)) = aws_lc {
                g.bench(BenchmarkId::new(AWS_LC, k), |b| {
                    let (sig, aws_public) = signed(i);
                    let aws_public = aws_public.as_ref().unwrap();
                    b.iter(|| {
                        let digest = Digest::import_less_safe(black_box(&digest), alg).unwrap();
                        black_box(aws_public)
                            .verify_digest_sig(&digest, black_box(sig))
                            .unwrap()
                    })
                });
            }
        }
        g.finish();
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
