// Prototype: searches the order of a Keccak round's instructions by timing them.
use std::arch::x86_64::*;
mod code;
mod orders;
unsafe extern "C" { fn mmap(a:*mut u8,n:usize,p:i32,f:i32,d:i32,o:i64)->*mut u8; }
const RC:[u64;24]=[1,0x8082,0x800000000000808a,0x8000000080008000,0x808b,0x80000001,0x8000000080008081,0x8000000000008009,0x8a,0x88,0x80008009,0x8000000a,0x8000808b,0x800000000000008b,0x8000000000008089,0x8000000000008003,0x8000000000008002,0x8000000000000080,0x800a,0x800000008000000a,0x8000000080008081,0x8000000000008080,0x80000001,0x8000000080008008];
#[repr(align(64))]struct T([u64;96]);
#[repr(align(64))]#[derive(Clone)]struct S([u64;200]);
pub struct R{n:&'static str,pre:&'static [&'static [u8]],body:&'static [&'static [u8]],post:&'static [&'static [u8]],regs:&'static [(u32,u32)]}
struct J{p:*mut u8,k:usize}
impl J{
 fn new()->J{let p=unsafe{mmap(std::ptr::null_mut(),1<<20,7,0x22,-1,0)};assert!(p as isize != -1);J{p,k:0}}
 // f(state rdi, table rsi, reps rdx)
 fn make(&mut self,r:&R,o:&[u16])->extern "C" fn(*mut u64,*const u64,u64){
  self.k=(self.k+1)%64;let b=unsafe{self.p.add(self.k*8192)};let mut v:Vec<u8>=vec![];
  v.extend([0x49,0x89,0xf1]);v.extend([0x48,0x8d,0xb7,0x20,3,0,0]); // mov r9,rsi; lea rsi,[rdi+800]
  for x in r.pre{v.extend_from_slice(x)}
  v.extend([0x49,0x89,0xd0]); // mov r8,rdx
  let outer=v.len();
  v.extend([0x4c,0x89,0xca]); // mov rdx,r9
  v.extend([0x49,0x8d,0x89,0,3,0,0]); // lea rcx,[r9+768]
  while v.len()%64!=0{v.push(0x90)}
  let top=v.len();
  for &i in o{v.extend_from_slice(r.body[i as usize])}
  v.extend([0x48,0x83,0xc2,64]);v.extend([0x48,0x39,0xca]); // add rdx,64; cmp rdx,rcx
  let d=top as i32-(v.len() as i32+6);v.extend([0x0f,0x85]);v.extend(d.to_le_bytes());
  v.extend([0x49,0xff,0xc8]); // dec r8
  let d=outer as i32-(v.len() as i32+6);v.extend([0x0f,0x85]);v.extend(d.to_le_bytes());
  for x in r.post{v.extend_from_slice(x)}
  v.extend([0xc5,0xf8,0x77,0xc3]);
  unsafe{std::ptr::copy_nonoverlapping(v.as_ptr(),b,v.len());std::mem::transmute(b)}
 }
}
fn tsc()->u64{unsafe{_mm_lfence();let t=_rdtsc();_mm_lfence();t}}
const REPS:u64=3;
fn time(f:extern "C" fn(*mut u64,*const u64,u64),s:&mut S,t:&T,n:usize,stop:u64)->u64{let mut b=u64::MAX;for i in 0..n{let a=tsc();f(s.0.as_mut_ptr(),t.0.as_ptr(),REPS);b=b.min(tsc()-a);if i==5&&b>stop{break}}b}
fn check(j:&mut J,r:&R,o:&[u16],t:&T){let run=|f:extern "C" fn(*mut u64,*const u64,u64)|{let mut s=S([0;200]);for i in 0..200{s.0[i]=(i as u64).wrapping_mul(0x9e3779b97f4a7c15)}f(s.0.as_mut_ptr(),t.0.as_ptr(),2);s.0};
 let id:Vec<u16>=(0..r.body.len() as u16).collect();let a=run(j.make(r,&id));let b=run(j.make(r,o));assert!(a==b,"order changes the result")}
struct Rng(u64);impl Rng{fn n(&mut self,m:usize)->usize{self.0^=self.0<<13;self.0^=self.0>>7;self.0^=self.0<<17;(self.0>>16) as usize%m}}
fn search(j:&mut J,r:&R,t:&T,secs:f64,seed:u64,init:&[u16])->(Vec<u16>,u64,u64,usize){
 let mut s=S([5;200]);let mut g=Rng(seed);let mut o=init.to_vec();let n=o.len();let dep=|a:u16,b:u16|{let((da,sa),(db,sb))=(r.regs[a as usize],r.regs[b as usize]);da&(sb|db)!=0||sa&db!=0};
 let f=j.make(r,&o);let t0=time(f,&mut s,t,3000,u64::MAX);let mut cur=t0;let st=std::time::Instant::now();let mut k=0;let mut best=(o.clone(),t0);
 while st.elapsed().as_secs_f64()<secs{k+=1;let mut c=o.clone();
  for _ in 0..1+g.n(3){let i=g.n(n);let x=c[i];let mut lo=i;while lo>0&&!dep(c[lo-1],x){lo-=1}let mut hi=i;while hi+1<n&&!dep(x,c[hi+1]){hi+=1}if hi==lo{continue}let p=lo+g.n(hi-lo+1);c.remove(i);c.insert(p,x);}
  let v=time(j.make(r,&c),&mut s,t,40,cur+cur/100);
  if v<=cur{let w=time(j.make(r,&c),&mut s,t,300,u64::MAX);let z=time(j.make(r,&o),&mut s,t,300,u64::MAX);if w<=z{o=c;cur=w.max(v);if w<best.1{best=(o.clone(),w)}}else{cur=z}}
  }
 (o,t0,cur,k)}
fn main(){
 let mut t=T([0;96]);for i in 0..24{for k in 0..4{t.0[4*i+k]=RC[i]}}
 let cpu=std::fs::read_to_string("/proc/cpuinfo").unwrap();println!("KZ {}",cpu.lines().find(|l|l.starts_with("model name")).unwrap());
 if !is_x86_feature_detected!("avx512vl"){println!("KZ no avx512");return}
 let mut j=J::new();
 let rs=[R{n:"o4",pre:code::VGK_O4_PRE,body:code::VGK_O4_BODY,post:code::VGK_O4_POST,regs:code::VGK_O4_REGS},R{n:"o8",pre:code::VGK_O8_PRE,body:code::VGK_O8_BODY,post:code::VGK_O8_POST,regs:code::VGK_O8_REGS},
  R{n:"z4",pre:code::VGK_Z4_PRE,body:code::VGK_Z4_BODY,post:code::VGK_Z4_POST,regs:code::VGK_Z4_REGS},R{n:"z8",pre:code::VGK_Z8_PRE,body:code::VGK_Z8_BODY,post:code::VGK_Z8_POST,regs:code::VGK_Z8_REGS}];
 let mode=std::env::args().nth(1).unwrap_or("search".into());let secs:f64=std::env::args().nth(2).map_or(60.,|x|x.parse().unwrap());
 let mut s=S([5;200]);
 for r in &rs{let mut v:Vec<(String,Vec<u16>)>=vec![("asis".into(),(0..r.body.len() as u16).collect())];for (n,o) in orders::ORDERS{if n.starts_with(r.n){check(&mut j,r,o,&t);v.push((n.to_string(),o.to_vec()))}}
  let mut b=vec![u64::MAX;v.len()];for _ in 0..60{for(i,x)in v.iter().enumerate(){b[i]=b[i].min(time(j.make(r,&x.1),&mut s,&t,200,u64::MAX))}}
  for(i,x)in v.iter().enumerate(){println!("KZ T {} {} {:.1}",r.n,x.0,b[i] as f64/REPS as f64)}}
 if mode=="time"{return}
 for r in &rs{let id:Vec<u16>=(0..r.body.len() as u16).collect();
  for seed in [0x1234567u64,0x9876543]{let(o,a,b,k)=search(&mut j,r,&t,secs,seed,&id);check(&mut j,r,&o,&t);println!("KZ S {} seed {seed:x} {:.1} -> {:.1} in {k}",r.n,a as f64/REPS as f64,b as f64/REPS as f64);println!("KZ O {} {:?}",r.n,o)}}
}
