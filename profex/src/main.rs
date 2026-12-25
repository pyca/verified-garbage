use std::hint::black_box;
use verified_garbage::ec::{P384, P521, PrivateKey, PublicKey};
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let op = a[1].as_str();
    let n: usize = a[2].parse().unwrap();
    let d384 = [7u8; 48];
    let mut d521 = [7u8; 66]; d521[0] = 1;
    let k384 = PrivateKey::<P384>::from_bytes(&d384);
    let k521 = PrivateKey::<P521>::from_bytes(&d521);
    let p384 = k384.public_key().unwrap();
    let p521 = k521.public_key().unwrap();
    let m = [0x5au8; 64];
    let s384 = k384.sign::<verified_garbage::hashes::sha384::Sha384>(&m).unwrap();
    let s521 = k521.sign::<verified_garbage::hashes::sha512::Sha512>(&m).unwrap();
    let t = std::time::Instant::now();
    for _ in 0..n {
        match op {
            "kg384" => { black_box(black_box(&k384).public_key().unwrap()); }
            "sign384" => { black_box(black_box(&k384).sign::<verified_garbage::hashes::sha384::Sha384>(black_box(&m)).unwrap()); }
            "ver384" => { black_box(black_box(&p384).verify::<verified_garbage::hashes::sha384::Sha384>(black_box(&m), &s384).unwrap()); }
            "ecdh384" => { black_box(black_box(&k384).exchange(&PublicKey::from_bytes(black_box(p384.as_bytes()))).unwrap()); }
            "kg521" => { black_box(black_box(&k521).public_key().unwrap()); }
            "sign521" => { black_box(black_box(&k521).sign::<verified_garbage::hashes::sha512::Sha512>(black_box(&m)).unwrap()); }
            "ver521" => { black_box(black_box(&p521).verify::<verified_garbage::hashes::sha512::Sha512>(black_box(&m), &s521).unwrap()); }
            "ecdh521" => { black_box(black_box(&k521).exchange(&PublicKey::from_bytes(black_box(p521.as_bytes()))).unwrap()); }
            _ => panic!(),
        }
    }
    eprintln!("{op}: {:.2} us", t.elapsed().as_secs_f64() * 1e6 / n as f64);
}
