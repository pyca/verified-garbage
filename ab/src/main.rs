//! Prototype: two builds of the library, timed in alternating slices.
use std::{hint::black_box,time::Instant};
type F=Box<dyn FnMut()>;
fn sd(i:&mut u64)->[u8;32]{*i+=1;let mut s=[7u8;32];s[..8].copy_from_slice(&i.to_le_bytes());s}
macro_rules! lib{($f:ident,$v:ident)=>{fn $f()->Vec<(String,F)>{let mut r:Vec<(String,F)>=vec![];
 macro_rules! dsa{($n:expr,$m:ident,$sk:ident,$vk:ident)=>{{use $v::$m::*;let mut i=0;r.push((format!("dsa{}-keygen",$n),Box::new(move||{let k=$sk::from_seed(&sd(&mut i));black_box(&k);})));
  let k=$sk::from_seed(&[7;32]).unwrap();let pk=k.verifying_key().as_bytes().clone();let sg=k.sign_deterministic(&[1,0,0,0],b"").unwrap();let mut a=0u32;
  r.push((format!("dsa{}-sign",$n),Box::new(move||{a=(a+1)%16;black_box(k.sign_deterministic(&a.to_le_bytes(),b"").unwrap());})));
  let(k2,p2)=($sk::from_seed(&[7;32]).unwrap(),pk.clone());let big=vec![7u8;16384];let s2=k2.sign_deterministic(&big,b"").unwrap();r.push((format!("dsa{}-verify",$n),Box::new(move||{$vk::from_bytes(black_box(&pk)).verify(&[1,0,0,0],b"",&sg).unwrap()})));r.push((format!("dsa{}-verify16k",$n),Box::new(move||{$vk::from_bytes(black_box(&p2)).verify(&big,b"",&s2).unwrap()})));}}}
 macro_rules! kem{($n:expr,$m:ident,$dk:ident,$ek:ident)=>{{use $v::$m::*;r.push((format!("kem{}-keygen",$n),Box::new(||{let k=$dk::from_seed(&[7;64]);black_box(&k);})));
  let k=$dk::from_seed(&[7;64]).unwrap();let ek=k.encapsulation_key().as_bytes().clone();let (_,ct)=k.encapsulation_key().encapsulate().unwrap();
  r.push((format!("kem{}-encaps",$n),Box::new(move||{black_box($ek::from_bytes(black_box(&ek)).unwrap().encapsulate().unwrap());})));
  r.push((format!("kem{}-decaps",$n),Box::new(move||{black_box(k.decapsulate(&ct).unwrap());})));}}}
 kem!(768,mlkem768,DecapsulationKey768,EncapsulationKey768);kem!(1024,mlkem1024,DecapsulationKey1024,EncapsulationKey1024);
 dsa!(44,mldsa44,SigningKey44,VerifyingKey44);dsa!(65,mldsa65,SigningKey65,VerifyingKey65);dsa!(87,mldsa87,SigningKey87,VerifyingKey87);r}}}
lib!(a,va);lib!(b,vb);
fn low(v:&[f64])->f64{let mut v=v.to_vec();v.sort_by(|a,b|a.total_cmp(b));let n=(v.len()/10).max(1);v[..n].iter().sum::<f64>()/n as f64}
fn main(){let q:Vec<String>=std::env::args().skip(1).collect();let secs:f64=std::env::var("SECS").map_or(4.0,|s|s.parse().unwrap());
 println!("CMP | operation | before µs | after µs | difference | halves |");
 for((n,mut x),(_,mut y))in a().into_iter().zip(b()){if !q.is_empty()&&!q.iter().any(|k|n.contains(k.as_str())){continue}
  let s=Instant::now();for _ in 0..200{x();y()}let k=((3.0e-4/(s.elapsed().as_secs_f64()/400.)) as usize/16).max(1)*16;
  let(mut p,mut r)=(vec![],vec![]);let s=Instant::now();let mut t=|f:&mut F|{let t=Instant::now();for _ in 0..k{f()}t.elapsed().as_secs_f64()*1e6/k as f64};
  while s.elapsed().as_secs_f64()<secs{if p.len()%2==0{p.push(t(&mut x));r.push(t(&mut y))}else{r.push(t(&mut y));p.push(t(&mut x))}}
  let h=p.len()/2;let d=|a:&[f64],b:&[f64]|100.*(low(b)/low(a)-1.);
  println!("CMP | {n} | {:.2} | {:.2} | {:+.1}% | {:+.1} {:+.1} |",low(&p),low(&r),d(&p,&r),d(&p[..h],&r[..h]),d(&p[h..],&r[h..]));}}
