//! ECDH over P-224 (`EcdhEcpointTest` vectors of
//! `ecdh_secp224r1_ecpoint_test.json`, public keys as SEC 1 octet strings).
//!
//! [`PrivateKey::exchange`] takes an uncompressed public key: a valid
//! vector must give its shared secret, an invalid one must be refused (or,
//! if not 57 bytes, cannot be passed), and the acceptable ones are
//! compressed keys, which cannot be passed either.

#![cfg(any(
    target_arch = "x86_64",
    target_arch = "x86",
    target_arch = "arm",
    target_arch = "aarch64",
    all(target_arch = "powerpc64", target_endian = "little"),
    target_arch = "riscv64"
))]

use verified_garbage::ec::{P224, PrivateKey, PublicKey};
use verified_garbage::error::InvalidKey;

use super::harness::{self, Count, Expectation};
use super::schema::{CurveGroup, EcdhCase};
use crate::require_vectors;

/// A private key of up to 29 bytes (Wycheproof writes them as signed
/// integers), as 28.
fn private_key(bytes: &[u8]) -> [u8; 28] {
    let bytes = bytes.strip_prefix(&[0]).unwrap_or(bytes);
    let mut d = [0; 28];
    d[28 - bytes.len()..].copy_from_slice(bytes);
    d
}

#[test]
fn ecdh_secp224r1_ecpoint_test() {
    require_vectors!();
    let file = harness::load::<CurveGroup, EcdhCase>("ecdh_secp224r1_ecpoint_test.json");
    let (checked, refused) = (Count::default(), Count::default());
    file.par_tests(|group, test| {
        assert_eq!(group.params.curve, "secp224r1");
        let key = PrivateKey::<P224>::from_bytes(&private_key(&test.case.private.0));
        let Ok(public) = <[u8; 57]>::try_from(&test.case.public.0[..]) else {
            assert_ne!(test.result, Expectation::Valid, "tcId {}", test.tc_id);
            return;
        };
        let result = key.exchange(&PublicKey::from_bytes(&public));
        #[cfg(target_arch = "x86_64")]
        {
            // A scalar of one makes ECDH an independent reference for the
            // standalone point check, regardless of this case's scalar.
            let mut one = [0; 28];
            let last = one.len() - 1;
            one[last] = 1;
            let reference = PrivateKey::<P224>::from_bytes(&one);
            let valid = P224::validate_public_key(&public);
            let expected = reference.exchange(&PublicKey::from_bytes(&public)).is_ok();
            assert_eq!(valid, expected, "point check, tcId {}", test.tc_id);
        }
        match test.result {
            Expectation::Valid => {
                let shared = result.map(|z| z.to_vec());
                let expected = Ok(test.case.shared.0.clone());
                assert_eq!(shared, expected, "tcId {}", test.tc_id);
                checked.add();
            }
            Expectation::Invalid | Expectation::Acceptable => {
                assert_eq!(result, Err(InvalidKey), "tcId {}", test.tc_id);
                refused.add();
            }
        }
    });
    assert!(checked.get() > 0 && refused.get() > 0);
}

/// `base - sub`, big-endian, for `sub <= base`.
fn sub_small(base: &[u8; 28], sub: u16) -> [u8; 28] {
    let mut d = *base;
    let mut rest = u32::from(sub);
    for b in d.iter_mut().rev() {
        let x = i32::from(*b) - (rest & 0xff) as i32;
        rest >>= 8;
        if x < 0 {
            *b = (x + 256) as u8;
            rest += 1;
        } else {
            *b = x as u8;
        }
    }
    d
}

/// The public keys of the two scalars whose `[k]G` the PPC64LE comb sets
/// after its last addition, `1235` and `n - 1235`, against the API itself: the
/// shared secret with the generator (the public key of one), by the separate
/// ECDH code, is each public key's `x`, and the two keys are reflections.
#[test]
fn public_key_fixed_scalars() {
    let mut one = [0; 28];
    one[27] = 1;
    let g = PrivateKey::<P224>::from_bytes(&one).public_key().unwrap();
    let mut k1 = [0; 28];
    k1[26] = (1235 >> 8) as u8;
    k1[27] = (1235 & 0xff) as u8;
    // The order of the group, `n` (SEC 2, secp224r1).
    let n: [u8; 28] = [
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x16,
        0xa2, 0xe0, 0xb8, 0xf0, 0x3e, 0x13, 0xdd, 0x29, 0x45, 0x5c, 0x5c, 0x2a, 0x3d,
    ];
    let kn = sub_small(&n, 1235);
    let mut xs = Vec::new();
    for d in [k1, kn] {
        let key = PrivateKey::<P224>::from_bytes(&d);
        let public = key.public_key().unwrap();
        let shared = key.exchange(&g).unwrap();
        assert_eq!(&public.as_bytes()[1..29], &shared[..]);
        xs.push(*public.as_bytes());
    }
    assert_eq!(xs[0][..29], xs[1][..29]);
    assert_ne!(xs[0][29..], xs[1][29..]);
}
