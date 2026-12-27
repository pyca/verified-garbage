//! Prototype check: both builds give the same deterministic signatures, and the first verifies the second's.
macro_rules! go{($m:ident,$sk:ident,$vk:ident,$n:expr)=>{{let mut tot=0;for i in 0..$n as u32{let mut s=[3u8;32];s[..4].copy_from_slice(&i.to_le_bytes());
 let a=va::$m::$sk::from_seed(&s).unwrap();let b=vb::$m::$sk::from_seed(&s).unwrap();let pk=a.verifying_key().as_bytes().clone();
 for j in 0..8u32{let l=(j as usize*37)%200;let msg=vec![j as u8;l];let x=a.sign_deterministic(&msg,b"ctx").unwrap();let y=b.sign_deterministic(&msg,b"ctx").unwrap();
 assert!(x[..]==y[..],"{} {i} {j}",stringify!($m));va::$m::$vk::from_bytes(&pk).verify(&msg,b"ctx",&y).unwrap();tot+=1}}println!("{} {tot} equal",stringify!($m))}}}
fn main(){go!(mldsa44,SigningKey44,VerifyingKey44,1000);go!(mldsa65,SigningKey65,VerifyingKey65,1000);go!(mldsa87,SigningKey87,VerifyingKey87,1000);}
