//! The ACVP tests of SLH-DSA (FIPS 205), for each parameter set: every
//! vector of key generation (the private and public key of each triple of
//! seeds), and of pure signature generation (hedged, with the vector's
//! `addrnd`, and deterministic) and verification, with the message and its
//! context string, from the vendored files, filtered copies of ACVP's
//! (`vectors/sources/nist-acvp-slh-dsa-*.toml`), which keep only those of
//! pure SLH-DSA with the external interface: HashSLH-DSA and the internal
//! interface (`M′` given) are not provided.

#![cfg(any(
    target_arch = "x86_64",
    target_arch = "x86",
    target_arch = "aarch64",
    all(target_arch = "powerpc64", target_endian = "little"),
    target_arch = "arm",
    target_arch = "riscv64"
))]

use crate::json_struct;

json_struct! {
    pub struct File<T> {
        #[json(rename = "testGroups")]
        pub groups: Vec<Group<T>>,
    }
}

json_struct! {
    pub struct Group<T> {
        #[json(rename = "parameterSet")]
        pub parameter_set: String,
        #[json(rename = "signatureInterface", default)]
        pub interface: String,
        #[json(rename = "preHash", default)]
        pub pre_hash: String,
        #[json(default)]
        pub deterministic: bool,
        pub tests: Vec<T>,
    }
}

json_struct! {
    pub struct KeyGen {
        #[json(rename = "skSeed")]
        pub sk_seed: String,
        #[json(rename = "skPrf")]
        pub sk_prf: String,
        #[json(rename = "pkSeed")]
        pub pk_seed: String,
        pub sk: String,
        pub pk: String,
    }
}

json_struct! {
    pub struct SigGen {
        pub sk: String,
        #[json(rename = "additionalRandomness", default)]
        pub addrnd: String,
        pub message: String,
        #[json(default)]
        pub context: String,
        pub signature: String,
    }
}

json_struct! {
    pub struct SigVer {
        pub pk: String,
        pub message: String,
        #[json(default)]
        pub context: String,
        pub signature: String,
        #[json(rename = "testPassed")]
        pub passed: bool,
    }
}

/// The groups of the parameter set `name` in the vendored file `json` that
/// test pure SLH-DSA with a context string (all of the file's, but those of
/// another parameter set).
pub fn groups<T: crate::json::FromJson>(name: &str, json: &str) -> Vec<Group<T>> {
    let file: File<T> = crate::json::parse(name, json);
    let groups: Vec<Group<T>> = file
        .groups
        .into_iter()
        .filter(|g| g.parameter_set == name)
        .filter(|g| g.interface.is_empty() || (g.interface == "external" && g.pre_hash == "pure"))
        .collect();
    assert!(!groups.is_empty());
    groups
}

/// Defines the tests of the parameter set named `$name`
/// (`"SLH-DSA-SHAKE-128s"`), of the module `$module`
/// (`verified_garbage::slhdsa_shake_128s`, …) and its keys `$SigningKey` and
/// `$VerifyingKey`, whose seeds are `$n` bytes; `$sign_once` says whether
/// signing is fast enough for the test `once`.
macro_rules! slhdsa_tests {
    ($name:literal, $module:ident, $SigningKey:ident, $VerifyingKey:ident, $n:literal, $sign_once:literal) => {
        use super::slhdsa::{KeyGen, SigGen, SigVer, groups};
        use crate::wycheproof::harness::par_each;
        use verified_garbage::error::{InvalidSignature, SlhDsaError};
        use verified_garbage::$module::{$SigningKey as SigningKey, $VerifyingKey as VerifyingKey};

        use verified_garbage_test_vectors::unhex;

        #[test]
        fn keygen() {
            let json = crate::vectors::text(
                "vectors/nist-acvp/SLH-DSA-keyGen-FIPS205/internalProjection.json",
            );
            let mut count = 0;
            for g in groups::<KeyGen>($name, &json) {
                for t in &g.tests {
                    let seed = [unhex(&t.sk_seed), unhex(&t.sk_prf), unhex(&t.pk_seed)].concat();
                    let key = SigningKey::from_seed(&seed[..].try_into().unwrap());
                    assert_eq!(key.as_bytes()[..], unhex(&t.sk)[..]);
                    assert_eq!(key.verifying_key().as_bytes()[..], unhex(&t.pk)[..]);
                    count += 1;
                }
            }
            assert_eq!(count, 10);
        }

        #[test]
        fn siggen() {
            let json = crate::vectors::text(
                "vectors/nist-acvp/SLH-DSA-sigGen-FIPS205/internalProjection.json",
            );
            let groups = groups::<SigGen>($name, &json);
            let tests: Vec<(bool, &SigGen)> = groups
                .iter()
                .flat_map(|g| g.tests.iter().map(|t| (g.deterministic, t)))
                .collect();
            assert_eq!(tests.len(), 14);
            // A slow set's signatures take seconds each on an emulated CPU.
            par_each(&tests, |&(deterministic, t)| {
                let key = SigningKey::from_bytes(&unhex(&t.sk)[..].try_into().unwrap());
                let (msg, ctx) = (unhex(&t.message), unhex(&t.context));
                let sig = if deterministic {
                    key.sign_deterministic(&msg, &ctx).unwrap()
                } else {
                    let addrnd: [u8; $n] = unhex(&t.addrnd).try_into().unwrap();
                    key.sign_with_randomness(&msg, &ctx, &addrnd).unwrap()
                };
                assert_eq!(sig[..], unhex(&t.signature)[..]);
                assert_eq!(key.verifying_key().verify(&msg, &ctx, &sig), Ok(()));
            });
        }

        #[test]
        fn sigver() {
            let json = crate::vectors::text(
                "vectors/nist-acvp/SLH-DSA-sigVer-FIPS205/internalProjection.json",
            );
            let mut count = 0;
            for g in groups::<SigVer>($name, &json) {
                for t in &g.tests {
                    let pk = VerifyingKey::from_bytes(&unhex(&t.pk)[..].try_into().unwrap());
                    // A signature of the wrong length is not one: `verify`
                    // takes only those of the right length.
                    let r = match unhex(&t.signature)[..].try_into() {
                        Ok(sig) => pk.verify(&unhex(&t.message), &unhex(&t.context), sig),
                        Err(_) => Err(InvalidSignature),
                    };
                    let expected = if t.passed {
                        Ok(())
                    } else {
                        Err(InvalidSignature)
                    };
                    assert_eq!(r, expected);
                    count += 1;
                }
            }
            assert_eq!(count, 14);
        }

        /// Each function once, with as little work as it can do, for a CPU
        /// that is emulated (`ci/cpu_tests.py`'s `slhdsa_once`), on which the
        /// other tests take too long: key generation; signing, both
        /// deterministic and hedged, if `$sign_once` (otherwise each only
        /// refuses a context string that is too long); and verification, of
        /// that signature or of one that is not valid.
        #[test]
        fn once() {
            let key = SigningKey::from_seed(&[7; 3 * $n]);
            let pk = key.verifying_key();
            let long = [0u8; 256];
            assert_eq!(
                key.sign_deterministic(b"", &long),
                Err(SlhDsaError::ContextTooLong)
            );
            assert_eq!(
                key.sign_with_randomness(b"", &long, &[7; $n]),
                Err(SlhDsaError::ContextTooLong)
            );
            if $sign_once {
                let sig = key.sign_deterministic(b"message", b"").unwrap();
                assert_eq!(pk.verify(b"message", b"", &sig), Ok(()));
                // Deterministic signing is hedged signing with `PK.seed` as
                // the randomness (FIPS 205 Algorithm 22).
                let addrnd = pk.as_bytes()[..$n].try_into().unwrap();
                assert_eq!(key.sign_with_randomness(b"message", b"", &addrnd), Ok(sig));
            } else {
                let sig = [0u8; VerifyingKey::SIGNATURE_SIZE];
                assert_eq!(pk.verify(b"message", b"", &sig), Err(InvalidSignature));
            }
        }

        /// Deterministic signing gives the same signature each time, which
        /// verifies.
        #[test]
        fn sign_deterministic() {
            let key = SigningKey::generate().unwrap();
            let sig = key.sign_deterministic(b"message", b"").unwrap();
            assert_eq!(sig, key.sign_deterministic(b"message", b"").unwrap());
            assert_eq!(key.verifying_key().verify(b"message", b"", &sig), Ok(()));
        }

        /// Hedged signing gives signatures that verify; context strings longer
        /// than 255 bytes are refused.
        #[test]
        fn sign_verify() {
            let key = SigningKey::generate().unwrap();
            let pk = key.verifying_key();
            let sig = key.sign(b"message", b"context").unwrap();
            assert_eq!(pk.verify(b"message", b"context", &sig), Ok(()));
            assert_eq!(pk.verify(b"message", b"other", &sig), Err(InvalidSignature));
            assert_eq!(pk.verify(b"other", b"context", &sig), Err(InvalidSignature));
            let long = [0u8; 256];
            assert_eq!(
                key.sign(b"message", &long),
                Err(SlhDsaError::ContextTooLong)
            );
            assert_eq!(
                key.sign_deterministic(b"message", &long),
                Err(SlhDsaError::ContextTooLong)
            );
            assert_eq!(
                key.sign_with_randomness(b"message", &long, &[0; $n]),
                Err(SlhDsaError::ContextTooLong)
            );
            assert_eq!(pk.verify(b"message", &long, &sig), Err(InvalidSignature));
            // Keys are their bytes.
            assert_eq!(&VerifyingKey::from_bytes(pk.as_bytes()), pk);
            let copy = SigningKey::from_bytes(key.as_bytes());
            assert_eq!(copy.as_bytes(), key.as_bytes());
            assert_eq!(copy.verifying_key(), pk);
            assert_eq!(VerifyingKey::SIZE, 2 * $n);
            assert_eq!(VerifyingKey::SIGNATURE_SIZE, sig.len());
            assert_eq!(SigningKey::SIZE, 4 * $n);
            assert_eq!(SigningKey::SEED_SIZE, 3 * $n);
            assert!(format!("{key:?}").starts_with(stringify!($SigningKey)));
            assert!(format!("{pk:?}").starts_with(stringify!($VerifyingKey)));
        }
    };
}

pub(crate) use slhdsa_tests;
