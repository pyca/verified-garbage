use std::time::Instant;
macro_rules! dsa { ($m:ident,$sk:ident,$op:expr,$n:expr)=>{{
 use verified_garbage::$m::*;
 let k=$sk::from_seed(&[0x42;32]).unwrap(); let sig=k.sign_deterministic(&[0x5a;64],b"").unwrap();
 for i in 0..$n { match $op { "keygen"=>{std::hint::black_box($sk::from_seed(&[0x42;32]).unwrap());},
  "sign"=>{std::hint::black_box(k.sign_deterministic(&[i as u8;64],b"").unwrap());},
  _=>{k.verifying_key().verify(&[0x5a;64],b"",&sig).unwrap();} } }
}}}
macro_rules! kem { ($m:ident,$dk:ident,$op:expr,$n:expr)=>{{
 use verified_garbage::$m::*;
 let k=$dk::from_seed(&[7u8;64]).unwrap(); let (_s,ct)=k.encapsulation_key().encapsulate().unwrap();
 for _ in 0..$n { match $op { "keygen"=>{std::hint::black_box($dk::from_seed(&[7u8;64]).unwrap());},
  "encaps"=>{std::hint::black_box(k.encapsulation_key().encapsulate().unwrap());},
  _=>{std::hint::black_box(k.decapsulate(&ct).unwrap());} } }
}}}

use std::sync::atomic::{AtomicU32,AtomicUsize,Ordering::Relaxed};
const N:usize=1<<22; static H:[AtomicU32;N]=[const{AtomicU32::new(0)};N]; static BASE:AtomicUsize=AtomicUsize::new(0);
extern "C" fn h(_:i32,_:*mut libc::siginfo_t,c:*mut libc::c_void){ unsafe{ let u=&*(c as *const libc::ucontext_t);
 #[cfg(target_arch="aarch64")] let pc=u.uc_mcontext.pc as usize;
 #[cfg(target_arch="x86_64")] let pc=u.uc_mcontext.gregs[libc::REG_RIP as usize] as usize;
 let i=pc.wrapping_sub(BASE.load(Relaxed))>>2; if i<N {H[i].fetch_add(1,Relaxed);} else {H[N-1].fetch_add(1,Relaxed);} }}
fn start(){ let m=std::fs::read_to_string("/proc/self/maps").unwrap(); BASE.store(usize::from_str_radix(m.split('-').next().unwrap(),16).unwrap(),Relaxed);
 unsafe{ let mut a:libc::sigaction=std::mem::zeroed(); a.sa_sigaction=h as extern "C" fn(i32,*mut libc::siginfo_t,*mut libc::c_void) as usize; a.sa_flags=libc::SA_SIGINFO|libc::SA_RESTART; libc::sigaction(libc::SIGPROF,&a,std::ptr::null_mut());
 let t=libc::timeval{tv_sec:0,tv_usec:1000}; let i=libc::itimerval{it_interval:t,it_value:t}; libc::setitimer(libc::ITIMER_PROF,&i,std::ptr::null_mut()); }}
fn main(){ start(); run();
 for (i,c) in H.iter().enumerate(){let c=c.load(Relaxed); if c>0 {println!("H {:x} {}",i*4,c);}} }
fn run(){ let a:Vec<String>=std::env::args().collect(); let op=a[2].as_str(); let n:u64=a[3].parse().unwrap();
 let t=Instant::now();
 match a[1].as_str(){ "44"=>dsa!(mldsa44,SigningKey44,op,n),"65"=>dsa!(mldsa65,SigningKey65,op,n),"87"=>dsa!(mldsa87,SigningKey87,op,n),
 "768"=>kem!(mlkem768,DecapsulationKey768,op,n), _=>kem!(mlkem1024,DecapsulationKey1024,op,n)}
 println!("{:.3} us",t.elapsed().as_secs_f64()*1e6/n as f64);
}
