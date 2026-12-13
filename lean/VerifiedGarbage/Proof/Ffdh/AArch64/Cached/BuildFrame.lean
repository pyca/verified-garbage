module

public import VerifiedGarbage.Proof.Ffdh.AArch64.Cached.Header
public import VerifiedGarbage.Proof.Ffdh.AArch64.Cached.PowerState
import Mathlib.Tactic.Ring
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega


/-! Packed canonical table entries use public digit arithmetic only. -/
@[expose] public section
namespace VG.Proof.Ffdh.AArch64.Cached
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64
open VG.Impl.Ffdh.AArch64.Cached
open VG.Proof.Bignum VG.Proof.Bignum.AArch64
open VG.Proof.MlKem.AArch64 (Keep)

def entryOffset (w j : Nat) : Nat := 24+8*w*(2+j)

theorem entryPtr_ok {s : State} {B ctx : Addr} {Z w j : Nat} {mi : BitVec 64}
 (good : Good s B Z w mi) (room : slot w 8≤Z)
 (context : word s.mem B (8*sCtx)=ctx) (digit : s.gpr .x3=BitVec.ofNat 64 j) :
 WP isa (.block entryPtr) s fun t =>
 (t.gpr .x17=off ctx (entryOffset w j) ∧ t.gpr .x12=BitVec.ofNat 64 w ∧ t.mem=s.mem) ∧
 Keep [.x3,.x12,.x17] s t := by
 have scale : ((BitVec.ofNat 64 j+2#64)*BitVec.ofNat 64 w) <<< 3=
   BitVec.ofNat 64 (8*w*(2+j)) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change ((BitVec.ofNat 64 j+BitVec.ofNat 64 2)*BitVec.ofNat 64 w)*BitVec.ofNat 64 8=_
  rw [←BitVec.ofNat_add,←BitVec.ofNat_mul,←BitVec.ofNat_mul]
  congr 1
  simp only [Nat.add_comm,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
 have address : (ctx+BitVec.ofNat 64 (8*w*(2+j)))+24#64=off ctx (entryOffset w j) := by
  rw [BitVec.add_assoc,show (24#64:Addr)=BitVec.ofNat 64 24 from rfl,←BitVec.ofNat_add]
  unfold off entryOffset
  congr 2
  omega_using []
 refine WP.keep [.x3,.x12,.x17] ?_ rfl rfl rfl
 unfold entryPtr
 brun [good.x0,hdr_enc (show sCtx<32 by decide),hdr_enc (show sW<32 by decide),
  header_read good room (show sCtx<32 by decide),header_read good room (show sW<32 by decide),
  context,good.hdr.hw,digit,scale,address]

end VG.Proof.Ffdh.AArch64.Cached

end

/-! Writable canonical context geometry and the initialized table prefix. -/
@[expose] public section
namespace VG.Proof.Ffdh.AArch64.Cached
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64
open VG.Proof.Bignum VG.Proof.Bignum.AArch64
open VG.Proof.MlKem.AArch64 (Keep)

structure ContextSpace (p : Parameters) (s : State) : Prop where
 writable : ∀ i<3+34*p.w,InRegions s.wr (off p.ctx (8*i)) 8
 outside : ∀ i<8*(3+34*p.w),p.Z≤ofs p.B (p.ctx+BitVec.ofNat 64 i)

theorem ContextSpace.after {p : Parameters} {s t : State} {rs : List Reg}
 (h : ContextSpace p s) (rest : Keep rs s t) : ContextSpace p t :=
 ⟨fun i hi => by rw [rest.wr];exact h.writable i hi,h.outside⟩

theorem entry_index (w j i : Nat) : entryOffset w j+8*i=8*(3+(2+j)*w+i) := by
 unfold entryOffset
 simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] <;>omega

theorem ContextSpace.entry_write {p : Parameters} {s : State} (h : ContextSpace p s)
 {j i : Nat} (hj : j<32) (hi : i<p.w) :
 InRegions s.wr (off p.ctx (entryOffset p.w j+8*i)) 8 := by
 rw [entry_index]
 apply h.writable
 have multiple := Nat.mul_le_mul_right p.w (show 2+j≤33 by omega_using [hj])
 omega_using [hi, multiple]

theorem ContextSpace.entry_read {p : Parameters} {s : State} (h : ContextSpace p s)
 {j i : Nat} (hj : j<32) (hi : i<p.w) :
 InRegions (s.rd++s.wr) (off p.ctx (entryOffset p.w j+8*i)) 8 :=
 let ⟨r,hr,contains⟩ := h.entry_write hj hi
 ⟨r,List.mem_append_right _ hr,contains⟩

theorem ContextSpace.entry_outside {p : Parameters} {s : State} (h : ContextSpace p s)
 {j i : Nat} (hj : j<32) (hi : i<8*p.w) :
 p.Z≤ofs p.B (off p.ctx (entryOffset p.w j)+BitVec.ofNat 64 i) := by
 have multiple := Nat.mul_le_mul_left (8*p.w) (show 2+j≤33 by omega_using [hj])
 have bound : entryOffset p.w j+i<8*(3+34*p.w) := by unfold entryOffset;omega_using [hi, multiple]
 have outside := h.outside (entryOffset p.w j+i) bound
 simpa only [off,BitVec.ofNat_add,BitVec.add_assoc] using outside

theorem entry_within (p : Parameters) {j : Nat} (hj : j<32) :
 entryOffset p.w j+8*p.w≤8*(3+34*p.w) := by
 have multiple := Nat.mul_le_mul_left (8*p.w) (show 2+j≤33 by omega_using [hj])
 unfold entryOffset
 omega_using [multiple]

theorem entry_fit (p : Parameters) {j : Nat} (hj : j<32) : entryOffset p.w j+8*p.w≤2^64 := by
 have multiple := Nat.mul_le_mul_left (8*p.w) (show 2+j≤33 by omega_using [hj])
 have := p.width
 unfold entryOffset
 omega_using [multiple, this]

def entryValue (p : Parameters) (j : Nat) : Nat :=
 Spec.Rsa.powMod p.G (Spec.Rsa.FixedBaseComb.exponent p.N j) p.P*2^(64*p.w)%p.P

def TablePrefix (p : Parameters) (n : Nat) (s : State) : Prop :=
 ∀ j<n,wv s.mem p.ctx (entryOffset p.w j) p.w=entryValue p j

theorem TablePrefix.after_inscr {p : Parameters} {n : Nat} {s t : State}
 (h : TablePrefix p n s) (space : ContextSpace p s) (limit : n≤32)
 (frame : InScr p.B p.Z s.mem t.mem) : TablePrefix p n t := by
 intro j hj
 apply Eq.trans (wv_congr fun i hi => Mem.readW_congr fun b hb => frame _ ?_) (h j hj)
 have outside := space.entry_outside (j:=j) (i:=8*i+b) (by omega_using [limit, hj]) (by omega_using [hi, hb])
 have same : off p.ctx (entryOffset p.w j+8*i)+BitVec.ofNat 64 b=
  off p.ctx (entryOffset p.w j)+BitVec.ofNat 64 (8*i+b) := by simp only [off,BitVec.ofNat_add,BitVec.add_assoc]
 rw [same]
 exact outside

theorem TablePrefix.extend {p : Parameters} {n : Nat} {s t : State}
 (h : TablePrefix p n s) (limit : n<32) (frame : Outside p.ctx (entryOffset p.w n) (8*p.w) s.mem t.mem)
 (value : wv t.mem p.ctx (entryOffset p.w n) p.w=entryValue p n) : TablePrefix p (n+1) t := by
 intro j hj
 by_cases same : j=n
 · simpa only [same] using value
 · have old : j<n := by omega_using [hj, same]
   have multiple := Nat.mul_le_mul_left (8*p.w) (show j+1≤n by omega_using [hj, same])
   have leftEq : entryOffset p.w j+8*p.w=24+16*p.w+(8*p.w)*(j+1) := by unfold entryOffset;simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm,Nat.mul_left_comm] <;>omega_using []
   have rightEq : entryOffset p.w n=24+16*p.w+(8*p.w)*n := by unfold entryOffset;simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm,Nat.mul_left_comm] <;>omega_using []
   have separate : entryOffset p.w j+8*p.w≤entryOffset p.w n := by rw [leftEq,rightEq];omega_using [multiple]
   exact (frame.wv (Or.inl separate) (by have := entry_fit p limit;omega_using [separate, this])).trans (h j old)

end VG.Proof.Ffdh.AArch64.Cached

end

/-! Table construction changes the workspace and table entries, preserving the canonical prefix. -/
@[expose] public section
namespace VG.Proof.Ffdh.AArch64.Cached
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64
open VG.Proof.Bignum VG.Proof.Bignum.AArch64

def tableStart (w : Nat) : Nat := 24+16*w

def buildWrites (p : Parameters) : List Region :=
 [⟨p.B,p.Z⟩,⟨off p.ctx (tableStart p.w),256*p.w⟩]

abbrev BuildFrame (p : Parameters) := Frame (buildWrites p)

theorem entryOffset_table (w j : Nat) : entryOffset w j=tableStart w+8*w*j := by
 unfold entryOffset tableStart
 ring

theorem buildTable_fit (p : Parameters) : tableStart p.w+256*p.w≤2^64 := by
 have := p.width
 unfold tableStart
 omega_using [this]

theorem BuildFrame.of_inscr {p : Parameters} {m m' : Mem} (h : InScr p.B p.Z m m') : BuildFrame p m m' := by
 intro x hx
 apply h
 have no := hx ⟨p.B,p.Z⟩ (by simp [buildWrites])
 change ¬ofs p.B x+1≤p.Z at no
 omega_using [no]

theorem BuildFrame.of_entry {p : Parameters} {m m' : Mem} {j : Nat} (inside : j<32)
 (h : Outside p.ctx (entryOffset p.w j) (8*p.w) m m') : BuildFrame p m m' := by
 have fit := entry_fit p inside
 have localFrame := outside_to_array (by have := p.positive;omega_using [fit, this]) fit h
 intro x hx
 apply localFrame x
 right
 have no := hx ⟨off p.ctx (tableStart p.w),256*p.w⟩ (by simp [buildWrites])
 have sub : (⟨off p.ctx (entryOffset p.w j),8*p.w⟩ : Region).Sub
   ⟨off p.ctx (tableStart p.w),256*p.w⟩ := by
  have span : 8*p.w*j+8*p.w≤256*p.w := by
   have le := Nat.mul_le_mul_left (8*p.w) (show j+1≤32 by omega_using [inside])
   have eq : 8*p.w*(j+1)=8*p.w*j+8*p.w := by ring
   rw [eq] at le
   omega_using [le]
  have hsub := Offset.sub_base (off p.ctx (tableStart p.w)) (d:=8*p.w*j) (n:=8*p.w) (k:=256*p.w) span
  simpa only [entryOffset_table,off,BitVec.ofNat_add,BitVec.add_assoc] using hsub
 have noEntry : ¬(⟨off p.ctx (entryOffset p.w j),8*p.w⟩ : Region).Contains x 1 := fun hi => no (sub x hi)
 change ¬ofs (off p.ctx (entryOffset p.w j)) x+1≤8*p.w at noEntry
 omega_using [noEntry]

theorem BuildFrame.prefix {p : Parameters} {s t : State} (space : ContextSpace p s)
 (frame : BuildFrame p s.mem t.mem) {i : Nat} (inside : i<tableStart p.w) :
 t.mem (p.ctx+BitVec.ofNat 64 i)=s.mem (p.ctx+BitVec.ofNat 64 i) := by
 apply frame
 intro r hr
 simp only [buildWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
 rcases hr with rfl | rfl
 · have outside := space.outside i (by unfold tableStart at inside;omega_using [inside])
   change ¬ofs p.B (p.ctx+BitVec.ofNat 64 i)+1≤p.Z
   omega_using [outside]
 · have fit := buildTable_fit p
   have shifted := (outside_shift_iff p.ctx (p.ctx+BitVec.ofNat 64 i)
    (by have := p.positive;omega_using [fit, this]) fit).mp (Or.inl (by
     rw [show ofs p.ctx (p.ctx+BitVec.ofNat 64 i)=i from Mem.sub_ofNat_toNat p.ctx (by omega_using [inside, fit])]
     exact inside))
   change ¬ofs (off p.ctx (tableStart p.w)) (p.ctx+BitVec.ofNat 64 i)+1≤256*p.w
   omega_using [shifted]

end VG.Proof.Ffdh.AArch64.Cached
