module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.KeygenPack
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.HighPackInit
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseVec
public import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.BitPack
public import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.Contracts
public import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.Loop
public import VerifiedGarbage.Proof.MlDsa.Contract
public import VerifiedGarbage.Proof.MlDsa.Pack.Written
public import VerifiedGarbage.Proof.MlKem.AArch64.Vec
public import VerifiedGarbage.Proof.MlKem.AArch64.Wp
public import VerifiedGarbage.TCB.AArch64.Target
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem
import VerifiedGarbage.Proof.Framework.AArch64.Tbl
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Basic
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.KeygenPackWritten
import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.Lit
import VerifiedGarbage.Proof.MlDsa.Pack.Arith
import VerifiedGarbage.Proof.MlDsa.Pack.Stream
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.KeygenPack
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.Contracts
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.BitPack
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.Lit
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub

/-! ### `MlDsa.AArch64.Optimized.KeygenPackField`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Impl.MlDsa.AArch64.Optimized.KeygenPack

def fieldValue (v : VReg → BitVec 128) (j : Nat) : BitVec 64 :=
  (vword (v (if j<4 then .v0 else .v1)) (j%4)).setWidth 64

def joined (d j : Nat) (acc value : BitVec 64) : BitVec 64 :=
  if d*j%64=0 then value else acc ||| (value <<< (d*j%64))

def fieldAcc (d j : Nat) (acc value : BitVec 64) : BitVec 64 :=
  if d*j%64+d>64 then value >>> (64-d*j%64) else joined d j acc value

def fieldMem (d j : Nat) (m : Mem) (out : Addr) (acc value : BitVec 64) : Mem :=
  if d*j%64+d≥64 then m.writeW (out+BitVec.ofNat 64 (d*j/64*8)) (joined d j acc value) else m

theorem field_ok (d j : Nat) (hd : d≤20) (hj : j<8) (s : State)
    (hw : d*j%64+d≥64 → InRegions s.wr (s.gpr .x2+BitVec.ofNat 64 (d*j/64*8)) 8) :
    WP isa (.block (field d j)) s fun t =>
      ((t.gpr .x9=fieldAcc d j (s.gpr .x9) (fieldValue s.v j) ∧
        t.mem=fieldMem d j s.mem (s.gpr .x2) (s.gpr .x9) (fieldValue s.v j)) ∧
       Keep [.x9,.x10,.x11] s t) ∧ t.v=s.v := by
  apply VG.Proof.MlKem.AArch64.WP.keepV (by dsimp only [field]; (repeat' split) <;> rfl)
  refine VG.Proof.MlDsa.AArch64.Arith.WP.keep _ ?_ (by dsimp only [field]; (repeat' split) <;> rfl) (hv:=by dsimp only [field]; (repeat' split) <;> rfl)
  have hs : d*j%64<64 := Nat.mod_lt _ (by decide)
  have hj4 : j%4<4 := Nat.mod_lt _ (by decide)
  have hidx : j%4*32<128 := by omega_using []
  have hd64 : ¬64≤d := by omega_using [hd]
  have hd64' : ¬64<d := by omega_using [hd]
  have hprod : d*j≤20*7 := Nat.mul_le_mul hd (by omega_using [hj])
  have ho : d*j/64*8<4096*8 := by omega_using [hprod]
  have ho8 : d*j/64*8%8=0 := by omega_using []
  by_cases hzero : d*j%64=0
  · by_cases hfull : d*j%64+d≥64
    · omega
    · have hnot : ¬d*j%64+d>64 := by omega_using [hd, hzero]
      simp only [field,hzero,↓reduceIte,List.cons_append,List.nil_append,fieldAcc,joined,fieldMem]
      arun [Option.bind_some,exec,Impl.MlKem.AArch64.mov,addr,Size.bytes,State.store,State.read,Mem.writeW,fieldValue,vword,hidx,Nat.zero_add,hd64,hd64']
  · by_cases hfull : d*j%64+d≥64
    · by_cases hcross : d*j%64+d>64
      · have hshift : 64-d*j%64<64 := by omega_using [hd, hj, hs, hj4, hidx, hd64, hd64', hprod, ho, ho8, hzero, hfull, hcross]
        simp only [field,hzero,hfull,hcross,↓reduceIte,List.cons_append,List.nil_append,fieldAcc,joined,fieldMem]
        arun [Option.bind_some,exec,Impl.MlKem.AArch64.mov,addr,Size.bytes,State.store,State.read,Mem.writeW,fieldValue,vword,hidx,hw hfull,hs,ho,ho8,hshift]
      · simp only [field,hzero,hfull,hcross,↓reduceIte,List.cons_append,List.nil_append,fieldAcc,joined,fieldMem]
        arun [Option.bind_some,exec,Impl.MlKem.AArch64.mov,addr,Size.bytes,State.store,State.read,Mem.writeW,fieldValue,vword,hidx,hw hfull,hs,ho,ho8]
    · have hcross : ¬d*j%64+d>64 := by omega_using [hfull]
      simp only [field,hzero,hfull,hcross,↓reduceIte,List.cons_append,List.nil_append,fieldAcc,joined,fieldMem]
      arun [Option.bind_some,exec,Impl.MlKem.AArch64.mov,addr,Size.bytes,State.store,State.read,Mem.writeW,fieldValue,vword,hidx,hs]

end VG.Proof.MlDsa.AArch64.Optimized.KeygenPack

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Impl.MlDsa.AArch64.Optimized.KeygenPack

structure FieldState where
  mem : Mem
  acc : BitVec 64

def fieldStep (d : Nat) (out : Addr) (value : Nat → BitVec 64) (j : Nat) (s : FieldState) : FieldState :=
  ⟨fieldMem d j s.mem out s.acc (value j),fieldAcc d j s.acc (value j)⟩

def fieldsRun (d : Nat) (out : Addr) (value : Nat → BitVec 64) (s : FieldState) : Nat → FieldState
  | 0 => s
  | j+1 => fieldStep d out value j (fieldsRun d out value s j)

theorem fields_ok (d c : Nat) (hd : d≤20) (hc : c≤8) (s : State)
    (hw : ∀off,off+8≤d*c/8 → InRegions s.wr (s.gpr .x2+BitVec.ofNat 64 off) 8) :
    WP isa (.block ((List.range c).flatMap (field d))) s fun t =>
      Keep [.x9,.x10,.x11] s t ∧ t.v=s.v ∧
      t.mem=(fieldsRun d (s.gpr .x2) (fieldValue s.v) ⟨s.mem,s.gpr .x9⟩ c).mem ∧
      t.gpr .x9=(fieldsRun d (s.gpr .x2) (fieldValue s.v) ⟨s.mem,s.gpr .x9⟩ c).acc := by
  let I := fun j t=>Keep [.x9,.x10,.x11] s t ∧ t.v=s.v ∧
    t.mem=(fieldsRun d (s.gpr .x2) (fieldValue s.v) ⟨s.mem,s.gpr .x9⟩ j).mem ∧
    t.gpr .x9=(fieldsRun d (s.gpr .x2) (fieldValue s.v) ⟨s.mem,s.gpr .x9⟩ j).acc
  refine wp_range_flatMap (M:=isa) I (fun j t hj ht=>?_) c (Nat.le_refl _) s
    ⟨Keep.refl _ _,rfl,rfl,rfl⟩
  rcases ht with ⟨hk,hv,hm,ha⟩
  refine WP.mono (field_ok d j hd (by omega_using [hc, hj]) t ?_) fun u ⟨⟨⟨hu9,hum⟩,hu⟩,huv⟩ => ?_
  · intro hf
    have hprod : d*(j+1)≤d*c := Nat.mul_le_mul_left d (by omega_using [hj])
    rw [Nat.mul_succ] at hprod
    simpa only [hk.wr,hk.get .x2] using hw (d*j/64*8) (by omega_using [hf, hprod])
  · refine ⟨(hk.trans hu).mono,huv.trans hv,?_,?_⟩
    · rw [hum,hk.get .x2,hv,hm,ha]
      rfl
    · rw [hu9,hv,ha]
      rfl

theorem fieldsRun_values (d : Nat) (out : Addr) (v w : Nat → BitVec 64) (s : FieldState)
    {n : Nat} (h : ∀j<n,v j=w j) : fieldsRun d out v s n=fieldsRun d out w s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fieldsRun,fieldsRun,ih (by intro j hj; exact h j (by omega_using [hj]))]
    simp only [fieldStep,h n (by omega_using [])]

theorem fieldsRun_acc_irrel (d : Nat) (hd : d≤20) (out : Addr) (v : Nat → BitVec 64)
    (m : Mem) (a b : BitVec 64) {n : Nat} (hn : 0<n) :
    fieldsRun d out v ⟨m,a⟩ n=fieldsRun d out v ⟨m,b⟩ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=0
    · subst n
      have h64 : ¬64≤d := by omega_using [hd]
      have h64' : ¬64<d := by omega_using [hd]
      simp only [fieldsRun,fieldStep,fieldMem,fieldAcc,joined,Nat.mul_zero,Nat.zero_mod,
        Nat.zero_add,h64,h64',↓reduceIte]
    · rw [fieldsRun,fieldsRun,ih (by omega_using [h])]

end VG.Proof.MlDsa.AArch64.Optimized.KeygenPack

end

/-! ### `MlDsa.AArch64.Optimized.KeygenPackWord`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
open VG VG.AArch64 VG.Spec.MlDsa

def encoded (b : Nat) (x : BitVec 32) : BitVec 32 :=
  Inverse.signCorrected (BitVec.ofNat 32 b-x)

theorem encoded_int {b : Nat} {x : BitVec 32} (hb : b<q) (hx : x.toNat<q) :
    (BitVec.ofNat 32 b-x).toInt=(b:Int)-x.toNat := by
  have hq : q=8380417 := rfl
  have ht := BitVec.toInt_eq_toNat_cond (BitVec.ofNat 32 b-x)
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat] at ht
  omega_using [hb, hx, hq, ht]

theorem encoded_nat {b : Nat} {x : BitVec 32} (hb : b<q) (hx : x.toNat<q) :
    (encoded b x).toNat=(b+q-x.toNat)%q := by
  have hq : q=8380417 := rfl
  have hv := encoded_int hb hx
  have hi := Inverse.signCorrected_int (BitVec.ofNat 32 b-x) (by rw [hv]; omega_using [hx, hq]) (by rw [hv]; omega_using [hb, hq])
  rw [hv] at hi
  have ht := BitVec.toInt_eq_toNat_cond (encoded b x)
  change (encoded b x).toInt=_ at hi
  rw [hq]
  by_cases h : x.toNat≤b
  · rw [ite_eq_right (by omega_using [h])] at hi
    omega
  · rw [ite_eq_left (by omega_using [h])] at hi
    omega

theorem encoded_bpVal {b : Nat} {x : BitVec 32} (hb : b<q) (hx : x.toNat<q) :
    (encoded b x).toNat=Pack.bpVal b x := by
  rw [encoded_nat hb hx]
  unfold Pack.bpVal
  rw [show x.setWidth 64=BitVec.ofNat 64 x.toNat by simp,Pack.subModQ_toNat hb hx]

end VG.Proof.MlDsa.AArch64.Optimized.KeygenPack

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (VChg wp_vop)
open VG.Impl.MlDsa.AArch64.Optimized.KeygenPack

theorem convert_ok {s : State} {rest : List Instr} {Q : State → Prop}
    (r : VReg) (hr : r∉[VReg.v4,.v16,.v17]) (b : Nat)
    (hb : ∀e<4,vword (s.v .v16) e=BitVec.ofNat 32 b)
    (hq : ∀e<4,vword (s.v .v17) e=8380417#32)
    (k : ∀t,VChg [r,.v4] s t →
      (∀e<4,vword (t.v r) e=encoded b (vword (s.v r) e)) → WP isa (.block rest) t Q) :
    WP isa (.block (convert r++rest)) s Q := by
  have hr4 : r≠.v4 := by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr; exact hr.1
  have hr17 : r≠.v17 := by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr; exact hr.2.2
  refine wp_vop (d:=r) rfl fun a ha => wp_vop (d:=.v4) rfl fun c hc =>
    wp_vop (d:=.v4) rfl fun d hd => wp_vop (d:=r) rfl fun t ht => ?_
  refine k t ((((ha.chg.trans hc.chg).trans hd.chg).trans ht.chg).mono (by simp)) ?_
  intro e he
  rw [ht.v,VG.AArch64.vword_map2 _ _ _ he,hd.get r hr4,hc.get r hr4,
    hd.v,Inverse.word_and,hc.v,VG.AArch64.vword_map2 _ _ _ he,
    hc.get .v17 (by decide),ha.get .v17 (Ne.symm hr17),hq e he,
    ha.v,VG.AArch64.vword_map2 _ _ _ he,hb e he]
  rfl

end VG.Proof.MlDsa.AArch64.Optimized.KeygenPack

end

/-! ### `MlDsa.AArch64.Optimized.KeygenPackWidth`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Optimized.KeygenPackBody`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Optimized.KeygenPackTail`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Impl.MlDsa.AArch64.Optimized.KeygenPack

def tailResult (nb : Nat) (m : Mem) (out : Addr) (acc : BitVec 64) : Mem × BitVec 64 :=
  let off := nb/8*8
  let rem := nb%8
  let m1 := if rem≥4 then m.writeW (out+BitVec.ofNat 64 off) (acc.setWidth 32) else m
  let a1 := if rem≥4 then acc>>>32 else acc
  let p := out+BitVec.ofNat 64 (off+rem/4*4)
  let m2 := if rem%4≥2 then (m1.writeW p (a1.setWidth 8)).writeW (p+1) ((a1>>>8).setWidth 8) else m1
  let a2 := if rem%4≥2 then a1>>>16 else a1
  let m3 := if rem%2=1 then m2.writeW (out+BitVec.ofNat 64 (nb-1)) (a2.setWidth 8) else m2
  (m3,a2)

def TailWidth (nb : Nat) : Prop := nb=3 ∨ nb=6 ∨ nb=9 ∨ nb=10 ∨ nb=13

theorem tail_ok (nb : Nat) (hn : TailWidth nb) (s : State)
    (hw : ∀off sz,off+sz≤nb → InRegions s.wr (s.gpr .x2+BitVec.ofNat 64 off) sz) :
    WP isa (.block (tail nb)) s fun t =>
      ((t.mem=(tailResult nb s.mem (s.gpr .x2) (s.gpr .x9)).1 ∧
        t.gpr .x9=(tailResult nb s.mem (s.gpr .x2) (s.gpr .x9)).2) ∧
       Keep [.x9] s t) ∧ t.v=s.v := by
  rcases hn with rfl|rfl|rfl|rfl|rfl
  · apply VG.Proof.MlKem.AArch64.WP.keepV (by rfl)
    refine VG.Proof.MlDsa.AArch64.Arith.WP.keep _ ?_ (by rfl) (hv:=rfl)
    have h0 : InRegions s.wr (s.gpr .x2) 1 := by simpa using hw 0 1 (by decide)
    have h1 := hw 1 1 (by decide)
    have h2 := hw 2 1 (by decide)
    dsimp only [tail,tailResult]
    simp only [Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub]
    arun [exec,addr,State.store,State.read,Size.bytes,Option.bind_some,h0,h1,h2,Mem.writeW,BitVec.add_assoc,←BitVec.shiftRight_add]
    all_goals rfl
  · apply VG.Proof.MlKem.AArch64.WP.keepV (by rfl)
    refine VG.Proof.MlDsa.AArch64.Arith.WP.keep _ ?_ (by rfl) (hv:=rfl)
    have h0 : InRegions s.wr (s.gpr .x2) 4 := by simpa using hw 0 4 (by decide)
    have h1 := hw 4 1 (by decide)
    have h2 := hw 5 1 (by decide)
    dsimp only [tail,tailResult]
    simp only [Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub]
    arun [exec,addr,State.store,State.read,Size.bytes,Option.bind_some,h0,h1,h2,Mem.writeW,BitVec.add_assoc,←BitVec.shiftRight_add]
    all_goals rfl
  · apply VG.Proof.MlKem.AArch64.WP.keepV (by rfl)
    refine VG.Proof.MlDsa.AArch64.Arith.WP.keep _ ?_ (by rfl) (hv:=rfl)
    have h0 := hw 8 1 (by decide)
    dsimp only [tail,tailResult]
    simp only [Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub]
    arun [exec,addr,State.store,State.read,Size.bytes,Option.bind_some,h0,Mem.writeW,BitVec.add_assoc,←BitVec.shiftRight_add]
    all_goals rfl
  · apply VG.Proof.MlKem.AArch64.WP.keepV (by rfl)
    refine VG.Proof.MlDsa.AArch64.Arith.WP.keep _ ?_ (by rfl) (hv:=rfl)
    have h0 := hw 8 1 (by decide)
    have h1 := hw 9 1 (by decide)
    dsimp only [tail,tailResult]
    simp only [Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub]
    arun [exec,addr,State.store,State.read,Size.bytes,Option.bind_some,h0,h1,Mem.writeW,BitVec.add_assoc,←BitVec.shiftRight_add]
    all_goals rfl
  · apply VG.Proof.MlKem.AArch64.WP.keepV (by rfl)
    refine VG.Proof.MlDsa.AArch64.Arith.WP.keep _ ?_ (by rfl) (hv:=rfl)
    have h0 := hw 8 4 (by decide)
    have h1 := hw 12 1 (by decide)
    dsimp only [tail,tailResult]
    simp only [Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub]
    arun [exec,addr,State.store,State.read,Size.bytes,Option.bind_some,h0,h1,Mem.writeW,BitVec.add_assoc,←BitVec.shiftRight_add]
    all_goals rfl

end VG.Proof.MlDsa.AArch64.Optimized.KeygenPack

end

end

/-! ### `MlDsa.AArch64.Optimized.KeygenPackLoads`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Optimized.KeygenPackLoad`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (VChg wp_ldrq)
open VG.Impl.MlDsa.AArch64.Optimized.KeygenPack

structure Constants (b : Nat) (s : State) : Prop where
  bias : ∀e<4,vword (s.v .v16) e=BitVec.ofNat 32 b
  modulus : ∀e<4,vword (s.v .v17) e=8380417#32

theorem Constants.chg {b : Nat} {s t : State} {rs : List VReg}
    (h : Constants b s) (k : VChg rs s t) (h16 : VReg.v16∉rs) (h17 : VReg.v17∉rs) :
    Constants b t := ⟨by rw [k.get _ h16]; exact h.bias,by rw [k.get _ h17]; exact h.modulus⟩

theorem loadOne_ok (signed : Bool) (b : Nat) {r : VReg}
    (hr : r∉[VReg.v4,.v16,.v17]) {s : State} (hc : signed=true → Constants b s)
    {off : Nat} (ho : off%16=0 ∧ off<65536)
    (hin : InRegions (s.rd++s.wr) (s.gpr .x0+BitVec.ofNat 64 off) 16)
    {rest : List Instr} {Q : State → Prop}
    (k : ∀t,VChg [r,.v4] s t → (signed=true → Constants b t) →
      (∀e<4,vword (t.v r) e=if signed then encoded b (vword (s.mem.read (s.gpr .x0+BitVec.ofNat 64 off) 16) e)
        else vword (s.mem.read (s.gpr .x0+BitVec.ofNat 64 off) 16) e) → WP isa (.block rest) t Q) :
    WP isa (.block (.ldrq r .x0 off :: ((if signed then convert r else [])++rest))) s Q := by
  have h16 : VReg.v16≠r := by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr; exact Ne.symm hr.2.1
  have h17 : VReg.v17≠r := by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr; exact Ne.symm hr.2.2
  refine wp_ldrq ho rfl hin fun a ha => ?_
  cases signed with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,List.nil_append]
    exact k a (ha.chg.mono (by simp)) (by simp) (by intro e he; rw [ha.v]; rfl)
  | true =>
    simp only [↓reduceIte]
    have ca := (hc rfl).chg ha.chg (by simpa using h16) (by simpa using h17)
    refine convert_ok r hr b ca.bias ca.modulus fun t ht hv => ?_
    have hk : VChg [r,.v4] s t := (ha.chg.trans ht).mono (by simp)
    refine k t hk (fun _=>(hc rfl).chg hk (by simp [h16]) (by simp [h17])) ?_
    intro e he
    rw [hv e he,ha.v]
    rfl

end VG.Proof.MlDsa.AArch64.Optimized.KeygenPack

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (VChg)
open VG.Impl.MlDsa.AArch64.Optimized.KeygenPack

def regAt (j : Nat) : VReg := if j=0 then .v0 else if j=1 then .v1 else if j=2 then .v2 else .v3

theorem regAt_small {j : Nat} : regAt j∈[VReg.v0,.v1,.v2,.v3] := by
  unfold regAt
  (repeat' split) <;> simp

theorem regAt_reserved {j : Nat} : regAt j∉[VReg.v4,.v16,.v17] := by
  unfold regAt
  (repeat' split) <;> decide

theorem regAt_distinct {i j : Nat} (hi : i<4) (hj : j<4) (hne : i≠j) : regAt i≠regAt j := by
  dsimp only [regAt]
  (repeat' split) <;> first | decide | omega

def loadCode (signed : Bool) (j : Nat) : List Instr :=
  .ldrq (regAt j) .x0 (16*j) :: (if signed then convert (regAt j) else [])

theorem loadCount_ok (signed : Bool) (b count : Nat) (hn : count≤4) (s : State)
    (hc : signed=true → Constants b s)
    (hin : ∀j<count,InRegions (s.rd++s.wr) (s.gpr .x0+BitVec.ofNat 64 (16*j)) 16) :
    WP isa (.block ((List.range count).flatMap (loadCode signed))) s fun t =>
      VChg [.v0,.v1,.v2,.v3,.v4] s t ∧ (signed=true → Constants b t) ∧
      ∀j<count,∀e<4,vword (t.v (regAt j)) e=
        if signed then encoded b (vword (s.mem.read (s.gpr .x0+BitVec.ofNat 64 (16*j)) 16) e)
        else vword (s.mem.read (s.gpr .x0+BitVec.ofNat 64 (16*j)) 16) e := by
  let I := fun n t=>VChg [.v0,.v1,.v2,.v3,.v4] s t ∧ (signed=true → Constants b t) ∧
    ∀j<n,∀e<4,vword (t.v (regAt j)) e=
      if signed then encoded b (vword (s.mem.read (s.gpr .x0+BitVec.ofNat 64 (16*j)) 16) e)
      else vword (s.mem.read (s.gpr .x0+BitVec.ofNat 64 (16*j)) 16) e
  refine wp_range_flatMap (M:=isa) I (fun j t hj ht=>?_) count (Nat.le_refl _) s ?_
  · rcases ht with ⟨hk,hct,hvals⟩
    rw [loadCode,←List.append_nil (if signed then convert (regAt j) else [])]
    refine loadOne_ok signed b regAt_reserved hct ⟨by omega_using [],by omega_using [hn, hj]⟩ ?_ fun u hu hcu hv => WP.block_nil_iff.mpr ?_
    · simpa only [hk.rd,hk.wr,hk.gpr] using hin j hj
    · refine ⟨(hk.trans hu).mono ?_,hcu,?_⟩
      · intro r hr
        simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with hr|rfl|rfl
        · simpa using hr
        · exact List.mem_append_left [.v4] regAt_small
        · simp
      · intro i hi e he
        by_cases hij : i=j
        · subst i
          rw [hv e he,hk.mem,hk.gpr]
        · have hi' : i<j := by omega_using [hi, hij]
          rw [hu.get (regAt i) (by simp [regAt_distinct (by omega_using [hn, hj, hi]) (by omega_using [hn, hj]) hij,
            show regAt i≠VReg.v4 by have := regAt_reserved (j:=i); simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at this; exact this.1])]
          exact hvals i hi' e he
  · exact ⟨VChg.refl _ _,hc,by intro j hj; omega⟩

end VG.Proof.MlDsa.AArch64.Optimized.KeygenPack

end

end

/-! ### `MlDsa.AArch64.Optimized.KeygenPackStreamMemory`, which only this module used -/

section

/-! ## From `KeygenPackStream.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
open VG VG.AArch64
open VG.Proof.MlDsa.Pack

def acc64 (G d j : Nat) : Nat := G%2^(d*j)/2^(64*(d*j/64))

theorem acc64_lt (G d j : Nat) : acc64 G d j<2^(d*j%64) := by
  have h := mod_div_lt G (d*j) (64*(d*j/64))
  simpa only [acc64,show d*j-64*(d*j/64)=d*j%64 by omega_using []] using h

theorem add64 (G d j : Nat) :
    acc64 G d j+(G/2^(d*j)%2^d)*2^(d*j%64)=
      G%2^(d*(j+1))/2^(64*(d*j/64)) := by
  unfold acc64
  rw [Nat.mul_succ,mod_two_pow_add,two_pow_split (show 64*(d*j/64)≤d*j by omega_using []),
    show d*j-64*(d*j/64)=d*j%64 by omega_using [],Nat.mul_assoc,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.mul_comm (2^(d*j%64))]

theorem ofNat_shift (v sh : Nat) :
    (BitVec.ofNat 64 v<<<sh)=BitVec.ofNat 64 (v*2^sh) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mod_mul_mod]

theorem joined_nat (d j a v : Nat) (ha : a<2^(d*j%64)) :
    joined d j (BitVec.ofNat 64 a) (BitVec.ofNat 64 v)=
      BitVec.ofNat 64 (a+v*2^(d*j%64)) := by
  unfold joined
  split
  · rename_i h
    have hz : a=0 := by simpa only [h,Nat.pow_zero,Nat.lt_one_iff] using ha
    simp only [hz,h,Nat.pow_zero,Nat.mul_one,Nat.zero_add]
  · rw [ofNat_shift,←BitVec.ofNat_or,Nat.or_comm,
      Nat.mul_comm v,←Nat.two_pow_add_eq_or_of_lt ha v,Nat.add_comm]

theorem joined_acc (G d j : Nat) :
    joined d j (BitVec.ofNat 64 (acc64 G d j)) (BitVec.ofNat 64 (G/2^(d*j)%2^d))=
      BitVec.ofNat 64 (G%2^(d*(j+1))/2^(64*(d*j/64))) := by
  rw [joined_nat _ _ _ _ (acc64_lt G d j),add64]

theorem joined_flush {G d j : Nat} (h : 64≤d*j%64+d) :
    joined d j (BitVec.ofNat 64 (acc64 G d j)) (BitVec.ofNat 64 (G/2^(d*j)%2^d))=
      BitVec.ofNat 64 (G/2^(64*(d*j/64))) := by
  rw [joined_acc]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  exact VG.Proof.MlKem.mod_pow_div_mod G (by rw [Nat.mul_succ]; omega_using [h])

end VG.Proof.MlDsa.AArch64.Optimized.KeygenPack

end

/-! ## From `KeygenPackCarry.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
open VG VG.AArch64

theorem digit_tail (G a d c : Nat) :
    (G/2^a%2^d)/2^c=G%2^(a+d)/2^(a+c) := by
  rw [Nat.pow_add 2 a c,←Nat.div_div_eq_div_mul,Nat.pow_add 2 a d,Nat.mod_mul_right_div_self]

theorem digit_lt64 (G d j : Nat) (hd : d≤20) : G/2^(d*j)%2^d<2^64 :=
  Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.pow_le_pow_right (by decide) (by omega_using [hd]))

theorem acc64_lt64 (G d j : Nat) : acc64 G d j<2^64 :=
  Nat.lt_of_lt_of_le (acc64_lt G d j)
    (Nat.pow_le_pow_right (by decide) (by omega_using []))

theorem fieldAcc_next (G d j : Nat) (hd : d≤20) (hn : d*(j+1)%64≠0) :
    fieldAcc d j (BitVec.ofNat 64 (acc64 G d j)) (BitVec.ofNat 64 (G/2^(d*j)%2^d))=
      BitVec.ofNat 64 (acc64 G d (j+1)) := by
  have ha : d*(j+1)=d*j+d := Nat.mul_succ _ _
  by_cases hc : 64<d*j%64+d
  · rw [fieldAcc,ite_eq_left hc]
    have hb : 64*(d*(j+1)/64)=d*j+(64-d*j%64) := by rw [ha]; omega_using [hd, hc]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (digit_lt64 G d j hd),BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (acc64_lt64 G d (j+1))]
    rw [digit_tail,acc64,hb,ha]
  · rw [fieldAcc,ite_eq_right hc,joined_acc]
    have hb : d*(j+1)/64=d*j/64 := by rw [ha] at hn ⊢; omega_using [hn, hc]
    rw [acc64,hb]

end VG.Proof.MlDsa.AArch64.Optimized.KeygenPack

end

/-! ## From `KeygenPackStreamMemory.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
open VG VG.AArch64 VG.Proof.MlDsa.Pack

def byteOf (G j : Nat) : Byte := BitVec.ofNat 8 (G/2^(8*j))

theorem word_byte (G k : Nat) {j : Nat} (hj : j<8) :
    (BitVec.ofNat 64 (G/2^(8*k))).extractLsb' (8*j) 8=byteOf G (k+j) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,
    VG.Proof.MlKem.mod_pow_div_mod _ (by omega_using [hj]),Nat.div_div_eq_div_mul,←Nat.pow_add,←Nat.mul_add]
  rfl

theorem joined_congr (d j : Nat) (a b v : BitVec 64) (h : d*j%64≠0 → a=b) :
    joined d j a v=joined d j b v := by
  by_cases hz : d*j%64=0
  · simp only [joined,hz,↓reduceIte]
  · rw [h hz]

theorem fieldAcc_congr (d j : Nat) (a b v : BitVec 64) (h : d*j%64≠0 → a=b) :
    fieldAcc d j a v=fieldAcc d j b v := by
  unfold fieldAcc
  rw [joined_congr d j a b v h]

theorem fields_written (G d : Nat) (hd : d≤20) (m : Mem) (out : Addr) (a : BitVec 64)
    {n : Nat} (hn : n≤8) :
    let f := fieldsRun d out (fun j=>BitVec.ofNat 64 (G/2^(d*j)%2^d)) ⟨m,a⟩ n
    Written m f.mem out (8*(d*n/64)) (byteOf G) ∧
      (d*n%64≠0 → f.acc=BitVec.ofNat 64 (acc64 G d n)) := by
  induction n with
  | zero =>
    simpa only [fieldsRun,Nat.mul_zero,Nat.zero_div,Nat.zero_mod,ne_eq,not_true_eq_false,false_implies,and_true] using Written.nil m out (byteOf G)
  | succ n ih =>
    obtain ⟨hw,ha⟩ := ih (by omega_using [hn])
    let f := fieldsRun d out (fun j=>BitVec.ofNat 64 (G/2^(d*j)%2^d)) ⟨m,a⟩ n
    have hj : joined d n f.acc (BitVec.ofNat 64 (G/2^(d*n)%2^d))=
        joined d n (BitVec.ofNat 64 (acc64 G d n)) (BitVec.ofNat 64 (G/2^(d*n)%2^d)) :=
      joined_congr d n _ _ _ ha
    constructor
    · by_cases hf : 64≤d*n%64+d
      · have hb : 8*(d*(n+1)/64)=8*(d*n/64)+8 := by rw [Nat.mul_succ]; omega_using [hd, hf]
        change Written m (fieldMem d n f.mem out f.acc _) out _ _
        rw [fieldMem,ite_eq_left hf,hj,joined_flush hf,hb,
          show 64*(d*n/64)=8*(8*(d*n/64)) by omega_using []]
        apply written_append hw ?_ (by have := Nat.mul_le_mul hd (show n≤8 by omega_using [hn]); omega_using [this])
        simpa only [Nat.mul_comm] using (written_word f.mem (out+BitVec.ofNat 64 (d*n/64*8)) 8
          (BitVec.ofNat 64 (G/2^(8*(8*(d*n/64)))))).congr (fun j hj=>word_byte G _ hj)
      · have hb : d*(n+1)/64=d*n/64 := by rw [Nat.mul_succ]; omega_using [hf]
        change Written m (fieldMem d n f.mem out f.acc _) out _ _
        rw [fieldMem,ite_eq_right hf,hb]
        exact hw
    · intro hnext
      change fieldAcc d n f.acc _= _
      rw [fieldAcc_congr d n f.acc (BitVec.ofNat 64 (acc64 G d n)) _ ha]
      exact fieldAcc_next G d n hd hnext

end VG.Proof.MlDsa.AArch64.Optimized.KeygenPack

end

end

end

/-! ### `MlDsa.AArch64.Optimized.KeygenPackInput`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.Arith
open VG.Proof.MlKem.AArch64 (VChg)
open VG.Impl.MlDsa.AArch64.Optimized.KeygenPack

def inputValue (signed : Bool) (b : Nat) (m : Mem) (p : Addr) (j : Nat) : BitVec 64 :=
  (if signed then encoded b (coeffAt m p j) else coeffAt m p j).setWidth 64

theorem inputWord (m : Mem) (p : Addr) (j : Nat) :
    vword (m.read (p+BitVec.ofNat 64 (16*(j/4))) 16) (j%4)=coeffAt m p j := by
  rw [VG.AArch64.vword_read16 _ _ (by omega_using []),BitVec.add_assoc,←BitVec.ofNat_add,
    show 16*(j/4)+4*(j%4)=4*j by omega_using []]
  rfl

theorem loadVec_ok (signed : Bool) (b c : Nat) (hc : c≤8) (hc4 : c%4=0) (s : State)
    (hconst : signed=true → Constants b s)
    (hin : ∀off,off+16≤4*c → InRegions (s.rd++s.wr) (s.gpr .x0+BitVec.ofNat 64 off) 16) :
    WP isa (.block (loadVec signed c)) s fun t =>
      VChg [.v0,.v1,.v2,.v3,.v4] s t ∧ (signed=true → Constants b t) ∧
      ∀j<c,fieldValue t.v j=inputValue signed b s.mem (s.gpr .x0) j := by
  have hcode : loadVec signed c=(List.range (c/4)).flatMap (loadCode signed) := by
    unfold loadVec
    congr 1
  rw [hcode]
  refine WP.mono (loadCount_ok signed b (c/4) (by omega_using [hc]) s hconst ?_) fun t ⟨hk,hct,hv⟩ => ?_
  · intro j hj
    exact hin _ (by omega_using [hj])
  · refine ⟨hk,hct,?_⟩
    intro j hj
    have hreg : regAt (j/4)=(if j<4 then VReg.v0 else .v1) := by
      unfold regAt
      (repeat' split) <;> first | rfl | omega
    have h := hv (j/4) (by omega_using [hc4, hj]) (j%4) (by omega_using [])
    rw [hreg,inputWord] at h
    exact congrArg (BitVec.setWidth 64) h

end VG.Proof.MlDsa.AArch64.Optimized.KeygenPack

end

end

/-! ## From `KeygenPackTailMemory.lean` -/

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Optimized/KeygenPackGroup.lean`, which only this module imported.
section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Impl.MlDsa.AArch64.Optimized.KeygenPack

def groupCode (signed : Bool) (_b d c : Nat) : List Instr :=
  loadVec signed c ++ (List.range c).flatMap (field d) ++ tail (d*c/8)

def groupResult (signed : Bool) (b d c : Nat) (m : Mem) (input out : Addr) : Mem × BitVec 64 :=
  let f := fieldsRun d out (inputValue signed b m input) ⟨m,0⟩ c
  tailResult (d*c/8) f.mem out f.acc

theorem group_ok (signed : Bool) (b d c : Nat) (hd : d≤20) (hc : 0<c) (hc8 : c≤8) (hc4 : c%4=0)
    (hn : TailWidth (d*c/8)) (s : State) (hconst : signed=true → Constants b s)
    (hin : ∀off,off+16≤4*c → InRegions (s.rd++s.wr) (s.gpr .x0+BitVec.ofNat 64 off) 16)
    (hout : ∀off sz,off+sz≤d*c/8 → InRegions s.wr (s.gpr .x2+BitVec.ofNat 64 off) sz) :
    WP isa (.block (groupCode signed b d c)) s fun t =>
      Keep [.x9,.x10,.x11] s t ∧ (signed=true → Constants b t) ∧
      t.mem=(groupResult signed b d c s.mem (s.gpr .x0) (s.gpr .x2)).1 ∧
      t.gpr .x9=(groupResult signed b d c s.mem (s.gpr .x0) (s.gpr .x2)).2 := by
  simp only [groupCode,List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (loadVec_ok signed b c hc8 hc4 s hconst hin) fun a ⟨ha,ca,hvalues⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (fields_ok d c hd hc8 a ?_) fun f ⟨hf,hfv,hfm,hfa⟩ => ?_
  · intro off ho
    simpa only [ha.wr,ha.gpr] using hout off 8 ho
  · have he : fieldsRun d (a.gpr .x2) (fieldValue a.v) ⟨a.mem,a.gpr .x9⟩ c=
        fieldsRun d (s.gpr .x2) (inputValue signed b s.mem (s.gpr .x0)) ⟨s.mem,0⟩ c := by
      rw [ha.gpr,ha.mem,fieldsRun_values d (s.gpr .x2) _ _ _ hvalues]
      exact fieldsRun_acc_irrel d hd _ _ _ _ _ hc
    rw [he] at hfm hfa
    refine WP.mono (tail_ok (d*c/8) hn f ?_) fun t ⟨⟨⟨htm,hta⟩,ht⟩,htv⟩ => ?_
    · intro off sz ho
      simpa only [hf.wr,ha.wr,hf.get .x2,ha.gpr] using hout off sz ho
    · refine ⟨((ha.keep.trans hf).trans ht).mono,?_,?_,?_⟩
      · intro h
        have hh := ca h
        exact ⟨by rw [htv,hfv]; exact hh.bias,by rw [htv,hfv]; exact hh.modulus⟩
      · rw [htm,hfm,hfa,hf.get .x2,ha.gpr]
        rfl
      · rw [hta,hfm,hfa,hf.get .x2,ha.gpr]
        rfl

end VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
end

end

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Optimized/KeygenPackAdvance.lean`, which only this module imported.
section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Keep)

def advance (d c : Nat) : List Instr :=
  [.addImm .x .x0 .x0 (4*c),.addImm .x .x2 .x2 (d*c/8),.subImm .x .x15 .x15 1]

theorem advance_ok (d c : Nat) (hd : d≤20) (hc : c≤8) (s : State) :
    WP isa (.block (advance d c)) s fun t =>
      ((t.gpr .x0=s.gpr .x0+BitVec.ofNat 64 (4*c) ∧
        t.gpr .x2=s.gpr .x2+BitVec.ofNat 64 (d*c/8) ∧
        t.gpr .x15=s.gpr .x15-1 ∧ t.mem=s.mem) ∧ Keep [.x0,.x2,.x15] s t) ∧ t.v=s.v := by
  have hh := Nat.mul_le_mul hd hc
  apply VG.Proof.MlKem.AArch64.WP.keepV (by rfl)
  refine VG.Proof.MlDsa.AArch64.Arith.WP.keep _ ?_ (by rfl) (hv := rfl)
  unfold advance
  have h4 : 4*c<4096 := by omega_using [hc]
  have h8 : d*c/8<4096 := by omega_using [hh]
  arun [exec,h4,h8]
  rfl

end VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
end

end

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
open VG VG.AArch64 VG.Proof.MlDsa.Pack

theorem slice_word (G base sh w : Nat) (h : sh+w≤64) :
    ((BitVec.ofNat 64 (G/2^base))>>>sh).setWidth w=BitVec.ofNat w (G/2^(base+sh)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow,VG.Proof.MlKem.mod_pow_div_mod _ h,
    Nat.div_div_eq_div_mul,←Nat.pow_add,BitVec.toNat_ofNat]

theorem smallWord_byte (G k n : Nat) {j : Nat} (hj : j<n) :
    (BitVec.ofNat (8*n) (G/2^(8*k))).extractLsb' (8*j) 8=byteOf G (k+j) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,
    VG.Proof.MlKem.mod_pow_div_mod _ (by omega_using [hj]),Nat.div_div_eq_div_mul,←Nat.pow_add,←Nat.mul_add]
  rfl

theorem written_small (G k n : Nat) (m : Mem) (out : Addr) :
    Written m (m.writeW out (BitVec.ofNat (8*n) (G/2^(8*k)))) out n (fun j=>byteOf G (k+j)) :=
  (written_word m out n _).congr fun _j hj=>smallWord_byte G k n hj

theorem slice_zero (G sh w : Nat) (h : sh+w≤64) :
    ((BitVec.ofNat 64 G)>>>sh).setWidth w=BitVec.ofNat w (G/2^sh) := by
  simpa only [Nat.pow_zero,Nat.div_one,Nat.zero_add] using slice_word G 0 sh w h

theorem tail_written (nb G : Nat) (hn : TailWidth nb) (m : Mem) (out : Addr) :
    Written m (tailResult nb m out (BitVec.ofNat 64 G)).1
      (out+BitVec.ofNat 64 (nb/8*8)) (nb%8) (byteOf G) := by
  rcases hn with rfl|rfl|rfl|rfl|rfl
  · simp [tailResult]
    rw [slice_zero G 8 8 (by decide),slice_zero G 16 8 (by decide)]
    have h0 := written_small G 0 1 (m) (out+BitVec.ofNat 64 0)
    simp only [Nat.mul_zero,Nat.pow_zero,Nat.div_one,Nat.zero_add] at h0
    have h1 := written_small G 1 1 ((m).writeW (out+BitVec.ofNat 64 0) (BitVec.ofNat 8 G)) ((out+BitVec.ofNat 64 0)+BitVec.ofNat 64 1)
    have p1 := written_append h0 h1 (by decide)
    have h2 := written_small G 2 1 (((m).writeW (out+BitVec.ofNat 64 0) (BitVec.ofNat 8 G)).writeW ((out+BitVec.ofNat 64 0)+BitVec.ofNat 64 1) (BitVec.ofNat 8 (G/2^8))) ((out+BitVec.ofNat 64 0)+BitVec.ofNat 64 2)
    have p2 := written_append p1 h2 (by decide)
    simpa only [BitVec.add_assoc,BitVec.add_zero] using p2
  · simp [tailResult, BitVec.add_assoc, ←BitVec.shiftRight_add]
    rw [slice_zero G 32 8 (by decide),slice_zero G 40 8 (by decide)]
    have h0 := written_small G 0 4 (m) (out+BitVec.ofNat 64 0)
    simp only [Nat.mul_zero,Nat.pow_zero,Nat.div_one,Nat.zero_add] at h0
    have h1 := written_small G 4 1 ((m).writeW (out+BitVec.ofNat 64 0) (BitVec.ofNat 32 G)) ((out+BitVec.ofNat 64 0)+BitVec.ofNat 64 4)
    have p1 := written_append h0 h1 (by decide)
    have h2 := written_small G 5 1 (((m).writeW (out+BitVec.ofNat 64 0) (BitVec.ofNat 32 G)).writeW ((out+BitVec.ofNat 64 0)+BitVec.ofNat 64 4) (BitVec.ofNat 8 (G/2^32))) ((out+BitVec.ofNat 64 0)+BitVec.ofNat 64 5)
    have p2 := written_append p1 h2 (by decide)
    simpa only [BitVec.add_assoc,BitVec.add_zero] using p2
  · simp [tailResult]
    have h0 := written_small G 0 1 (m) (out+BitVec.ofNat 64 8)
    simp only [Nat.mul_zero,Nat.pow_zero,Nat.div_one,Nat.zero_add] at h0
    simpa only [BitVec.add_assoc,BitVec.add_zero] using h0
  · simp [tailResult, BitVec.add_assoc]
    rw [slice_zero G 8 8 (by decide)]
    have h0 := written_small G 0 1 (m) (out+BitVec.ofNat 64 8)
    simp only [Nat.mul_zero,Nat.pow_zero,Nat.div_one,Nat.zero_add] at h0
    have h1 := written_small G 1 1 ((m).writeW (out+BitVec.ofNat 64 8) (BitVec.ofNat 8 G)) ((out+BitVec.ofNat 64 8)+BitVec.ofNat 64 1)
    have p1 := written_append h0 h1 (by decide)
    simpa only [BitVec.add_assoc,BitVec.reduceAdd] using p1
  · simp [tailResult]
    rw [slice_zero G 32 8 (by decide)]
    have h0 := written_small G 0 4 (m) (out+BitVec.ofNat 64 8)
    simp only [Nat.mul_zero,Nat.pow_zero,Nat.div_one,Nat.zero_add] at h0
    have h1 := written_small G 4 1 ((m).writeW (out+BitVec.ofNat 64 8) (BitVec.ofNat 32 G)) ((out+BitVec.ofNat 64 8)+BitVec.ofNat 64 4)
    have p1 := written_append h0 h1 (by decide)
    simpa only [BitVec.add_assoc,BitVec.reduceAdd] using p1

end VG.Proof.MlDsa.AArch64.Optimized.KeygenPack

end

/-! ## From `KeygenPackGroupMemory.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
open VG VG.AArch64 VG.Proof.MlDsa.Pack

theorem byteOf_div (G k j : Nat) : byteOf (G/2^(8*k)) j=byteOf G (k+j) := by
  unfold byteOf
  rw [Nat.div_div_eq_div_mul,←Nat.pow_add,←Nat.mul_add]

theorem stream_written (G d c : Nat) (hd : d≤20) (hc : c≤8)
    (halign : d*c%8=0) (ht : TailWidth (d*c/8)) (hG : G<2^(d*c))
    (m : Mem) (out : Addr) (a : BitVec 64) :
    let f := fieldsRun d out (fun j=>BitVec.ofNat 64 (G/2^(d*j)%2^d)) ⟨m,a⟩ c
    Written m (tailResult (d*c/8) f.mem out f.acc).1 out (d*c/8) (byteOf G) := by
  dsimp only
  obtain ⟨hw,ha⟩ := fields_written G d hd m out a hc
  have hnz : d*c%64≠0 := by rcases ht with h|h|h|h|h <;> omega
  have hdiv : d*c/8/8=d*c/64 := by omega_using []
  have hacc : acc64 G d c=G/2^(8*(d*c/8/8*8)) := by
    rw [acc64,Nat.mod_eq_of_lt hG,hdiv]
    congr 2
    omega_using []
  rw [ha hnz,hacc]
  have htail := tail_written (d*c/8) (G/2^(8*(d*c/8/8*8))) ht
    (fieldsRun d out (fun j=>BitVec.ofNat 64 (G/2^(d*j)%2^d)) ⟨m,a⟩ c).mem out
  have htail' := htail.congr fun j _=>byteOf_div G (d*c/8/8*8) j
  have hbase : d*c/8/8*8=8*(d*c/64) := by omega_using []
  rw [hbase] at htail'
  have hlength : 8*(d*c/64)+d*c/8%8=d*c/8 := by omega_using []
  have hh := written_append hw htail' (by have := Nat.mul_le_mul hd hc; omega_using [this])
  simpa only [hlength,hbase] using hh

end VG.Proof.MlDsa.AArch64.Optimized.KeygenPack

end

/-! ## From `KeygenPackGroupBytes.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
open VG VG.AArch64 VG.Proof.MlDsa.Pack
open VG.Proof.MlKem (digits)

theorem group_written (signed : Bool) (b d c : Nat) (hd : d≤20) (hc : c≤8)
    (halign : d*c%8=0) (ht : TailWidth (d*c/8)) (m : Mem) (input out : Addr)
    (V : Nat → Nat) (hV : ∀j<c,V j<2^d)
    (hin : ∀j<c,inputValue signed b m input j=BitVec.ofNat 64 (V j)) :
    Written m (groupResult signed b d c m input out).1 out (d*c/8)
      (byteOf (digits d ((List.range c).map V))) := by
  let G := digits d ((List.range c).map V)
  have hf := fieldsRun_values d out (inputValue signed b m input)
    (fun j=>BitVec.ofNat 64 (G/2^(d*j)%2^d)) ⟨m,0⟩ (fun j hj=>by
      rw [hin j hj,digits_range_get hV hj])
  unfold groupResult
  rw [hf]
  exact stream_written G d c hd hc halign ht (digits_range_lt hV) m out 0

end VG.Proof.MlDsa.AArch64.Optimized.KeygenPack

end

/-! ## From `KeygenPackValues.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.Pack

def fieldValueNat (signed : Bool) (b : Nat) (x : BitVec 32) : Nat :=
  if signed then VG.Proof.MlDsa.AArch64.Pack.bpVal b x else x.toNat

theorem inputValue_nat (signed : Bool) (b : Nat) (m : Mem) (input : Addr) (j : Nat)
    (hb : b<q) (hx : (coeffAt m input j).toNat<q) :
    inputValue signed b m input j=BitVec.ofNat 64 (fieldValueNat signed b (coeffAt m input j)) := by
  cases signed
  · simp [inputValue,fieldValueNat]
  · simp only [inputValue,fieldValueNat,↓reduceIte]
    rw [show (encoded b (coeffAt m input j)).setWidth 64=
      BitVec.ofNat 64 (encoded b (coeffAt m input j)).toNat by simp,
      encoded_bpVal hb hx]

theorem inputValue_shift (signed : Bool) (b : Nat) (m : Mem) (input : Addr) (k j : Nat) :
    inputValue signed b m (input+BitVec.ofNat 64 (4*k)) j=inputValue signed b m input (k+j) := by
  unfold inputValue coeffAt
  rw [BitVec.add_assoc,←BitVec.ofNat_add,←Nat.mul_add]

theorem inputValue_frame (signed : Bool) (b : Nat) {m t : Mem} {input : Addr}
    {rs : List Region} (h : Frame rs m t)
    (hs : ∀r∈rs,(polyRegion input).Disjoint r) {j : Nat} (hj : j<256) :
    inputValue signed b t input j=inputValue signed b m input j := by
  unfold inputValue
  rw [coeffAt_frame h hs hj]

end VG.Proof.MlDsa.AArch64.Optimized.KeygenPack

end

/-! ## From `KeygenPackBody.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.Pack
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Proof.MlKem (digits)

abbrev widthRegs : List Reg := [.x0,.x2,.x9,.x10,.x11,.x15]
def widthBody (signed : Bool) (b d c : Nat) : List Instr := groupCode signed b d c ++ advance d c

theorem body_ok (signed : Bool) (b d c : Nat) (hd : d≤20) (hc : 0<c) (hc8 : c≤8)
    (hc4 : c%4=0) (halign : d*c%8=0) (ht : TailWidth (d*c/8)) (s : State)
    (hconst : signed=true → Constants b s)
    (hin : ∀off,off+16≤4*c → InRegions (s.rd++s.wr) (s.gpr .x0+BitVec.ofNat 64 off) 16)
    (hout : ∀off sz,off+sz≤d*c/8 → InRegions s.wr (s.gpr .x2+BitVec.ofNat 64 off) sz)
    (V : Nat → Nat) (hV : ∀j<c,V j<2^d)
    (hvalues : ∀j<c,inputValue signed b s.mem (s.gpr .x0) j=BitVec.ofNat 64 (V j)) :
    WP isa (.block (widthBody signed b d c)) s fun t=>
      Written s.mem t.mem (s.gpr .x2) (d*c/8) (byteOf (digits d ((List.range c).map V))) ∧
      t.gpr .x0=s.gpr .x0+BitVec.ofNat 64 (4*c) ∧
      t.gpr .x2=s.gpr .x2+BitVec.ofNat 64 (d*c/8) ∧
      t.gpr .x15=s.gpr .x15-1 ∧ Keep widthRegs s t ∧ (signed=true → Constants b t) := by
  rw [widthBody,WP.block_append_iff]
  refine WP.mono (group_ok signed b d c hd hc hc8 hc4 ht s hconst hin hout) fun a ⟨hk,ha,hm,_⟩=>?_
  refine WP.mono (advance_ok d c hd hc8 a) fun t ⟨⟨⟨h0,h2,h15,htm⟩,kt⟩,hv⟩=>?_
  refine ⟨?_,?_,?_,?_,(hk.trans kt).mono,?_⟩
  · rw [htm,hm]
    exact group_written signed b d c hd hc8 halign ht s.mem (s.gpr .x0) (s.gpr .x2) V hV hvalues
  · rw [h0,hk.get .x0]
  · rw [h2,hk.get .x2]
  · rw [h15,hk.get .x15]
  · intro hh
    have hh' := ha hh
    exact ⟨by rw [hv];exact hh'.bias,by rw [hv];exact hh'.modulus⟩

end VG.Proof.MlDsa.AArch64.Optimized.KeygenPack

end

end

end

/-! ## From `KeygenPackSetup.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.KeygenPack
open VG.Proof.MlKem.AArch64 (Keep wp_vop)
open VG.Proof.MlDsa.AArch64.Optimized.ResidentMask (ConstKeep)
open VG.Proof.MlDsa.AArch64.Optimized.HighPack (SetupKeep repeatedWord repeatedWord_lane)

theorem vc_ok (s : State) (d : VReg) (n : Nat) :
    WP isa (.block (vc d n)) s fun t=>ConstKeep d s t ∧ t.v d=repeatedWord n := by
  rw [vc,WP.block_append_iff]
  refine WP.mono (VG.Proof.MlKem.AArch64.movImm_ok s .x9 (BitVec.ofNat 64 n)) fun a ha=>?_
  refine wp_vop (d:=d) rfl fun t ht=>WP.block_nil_iff.mpr ⟨?_,?_⟩
  · refine ⟨fun r hr=>?_,fun r hr=>?_,?_,?_,?_,?_⟩
    · rw [ht.gpr,ha.2.1 r hr]
    · rw [ht.other r hr,ha.2.2]
    · rw [ht.mem,ha.2.2]
    · rw [ht.rd,ha.2.2]
    · rw [ht.wr,ha.2.2]
    · rw [ht.sp,ha.2.2]
  · rw [ht.v,ha.1]
    simp [repeatedWord]

theorem constants_ok (s : State) (b : Nat) :
    WP isa (.block (vc .v16 b ++ vc .v17 8380417)) s fun t=>
      SetupKeep [.v16,.v17] s t ∧ Constants b t := by
  rw [WP.block_append_iff]
  refine WP.mono (vc_ok s .v16 b) fun a ha=>?_
  refine WP.mono (vc_ok a .v17 8380417) fun t ht=>?_
  refine ⟨(SetupKeep.ofConst ha.1).trans (SetupKeep.ofConst ht.1),?_,?_⟩
  · intro e he
    rw [ht.1.vec .v16 (by decide),ha.2,repeatedWord_lane _ he]
  · intro e he
    rw [ht.2,repeatedWord_lane _ he]

theorem setup_ok (signed : Bool) (b : Nat) (s : State) :
    WP isa (.block (setup signed b)) s fun t=>
      Keep [.x2,.x9] s t ∧ t.mem=s.mem ∧
      t.gpr .x2=(if signed then s.gpr .x3 else s.gpr .x2) ∧
      (signed=true → Constants b t) := by
  cases signed
  · exact WP.block_nil_iff.mpr ⟨Keep.refl _ _,rfl,rfl,by simp⟩
  · simp only [setup,↓reduceIte,List.cons_append,List.nil_append]
    refine VG.Proof.MlKem.AArch64.wp_mov fun a ha h2=>?_
    refine WP.mono (constants_ok a b) fun t ⟨ht,hc⟩=>?_
    refine ⟨?_,ht.mem.trans ha.mem,?_,fun _=>hc⟩
    · exact ⟨fun r hr=>by rw [ht.gpr r (by simp_all),ha.gpr r (by simp_all)],
        ht.rd.trans ha.rd,ht.wr.trans ha.wr,ht.sp.trans ha.sp,fun r hr=>by
          rw [ht.vec r (by rcases r <;> simp_all [preservedV])];exact ha.vcs r hr⟩
    · rw [ht.gpr .x2 (by decide),h2]

end VG.Proof.MlDsa.AArch64.Optimized.KeygenPack

end

/-! ## From `KeygenPackWidthLoop.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.Pack
open VG.Proof.MlDsa.AArch64.Pack (Shape)
open VG.Proof.MlKem.AArch64 (Keep ptr_add)
open VG.Proof.MlKem (digits)

structure WidthInv (signed : Bool) (b d c : Nat) (m : Mem) (input out : Addr)
    (B : Nat → Byte) (start : State) (i : Nat) (s : State) : Prop where
  input : s.gpr .x0=input+BitVec.ofNat 64 (4*c*i)
  output : s.gpr .x2=out+BitVec.ofNat 64 (d*c/8*i)
  bytes : ∀j<d*c/8*i,s.mem (out+BitVec.ofNat 64 j)=B j
  frame : Frame [⟨out,32*d⟩] m s.mem
  keep : Keep widthRegs start s
  constants : signed=true → Constants b s

section
variable (signed : Bool) (b d c : Nat) (hs : Shape d c (d*c/8)) (hc4 : c%4=0)
  (ht : TailWidth (d*c/8)) (start : State) (input out : Addr) (V : Nat → Nat) (B : Nat → Byte)
  (hin : polyRegion input ∈ start.rd++start.wr) (hout : (⟨out,32*d⟩:Region)∈start.wr)
  (hsep : (polyRegion input).Disjoint ⟨out,32*d⟩)
  (hv : ∀j<256,V j<2^d)
  (hvalues : ∀j<256,inputValue signed b start.mem input j=BitVec.ofNat 64 (V j))
  (hbytes : ∀i<256/c,∀j<d*c/8,
    byteOf (digits d ((List.range c).map fun k=>V (c*i+k))) j=B (d*c/8*i+j))
include hs hc4 ht hin hout hsep hv hvalues hbytes

theorem width_step {i : Nat} (hi : i<256/c) {s : State}
    (h : WidthInv signed b d c start.mem input out B start i s) :
    WP isa (.block (widthBody signed b d c)) s fun t=>
      WidthInv signed b d c start.mem input out B start (i+1) t ∧ t.gpr .x15=s.gpr .x15-1 := by
  obtain ⟨hci,hbi⟩ := hs.group hi
  have hpoly : 4*c*i+4*c≤1024 := by simpa only [Nat.mul_add,Nat.mul_assoc] using Nat.mul_le_mul_left 4 hci
  have hn : 32*d<2^64 := by have := hs.d20;omega_arith
  have hg : d*c%8=0 := by have := hs.dc;omega_arith
  refine WP.mono (body_ok signed b d c hs.d20 hs.c0 hs.c8 hc4 hg ht s h.constants ?_ ?_
    (fun j=>V (c*i+j)) (fun j hj=>hv _ (by omega_arith)) ?_) fun t ⟨hw,h0,h2,h15,hk,hc⟩=>?_
  · intro off hoff
    rw [h.input,ptr_add,h.keep.rd,h.keep.wr]
    exact ⟨_,hin,Offset.contains_base input (by omega_arith) (by omega_arith)⟩
  · intro off sz hoff
    rw [h.output,ptr_add,h.keep.wr]
    exact ⟨_,hout,Offset.contains_base out (by omega_arith) (by omega_arith)⟩
  · intro j hj
    have hij : c*i+j<256 := by omega_arith
    rw [h.input,show 4*c*i=4*(c*i) by rw [Nat.mul_assoc],inputValue_shift,
      inputValue_frame signed b h.frame (by intro r hr;simp only [List.mem_singleton] at hr;subst r;exact hsep) hij]
    exact hvalues _ (by omega_arith)
  · have hw' := hw.congr (hbytes i hi)
    rw [h.output] at hw'
    obtain ⟨hf,hb⟩ := Written.step h.frame h.bytes hw' hbi hn
    refine ⟨⟨?_,?_,?_,hf,(h.keep.trans hk).mono,hc⟩,h15⟩
    · rw [h0,h.input,ptr_add,Nat.mul_succ]
    · rw [h2,h.output,ptr_add,Nat.mul_succ]
    · simpa only [Nat.mul_succ] using hb

theorem width_loop {s : State} (h0 : s.gpr .x0=input) (h2 : s.gpr .x2=out)
    (hm : s.mem=start.mem) (hk : Keep widthRegs start s)
    (hc : signed=true → Constants b s) (h15 : s.gpr .x15=BitVec.ofNat 64 (256/c)) :
    WP isa (.loop (.block (widthBody signed b d c)) (.nonzero .x .x15)) s fun t=>
      (∀j<32*d,t.mem (out+BitVec.ofNat 64 j)=B j) ∧
      Frame [⟨out,32*d⟩] start.mem t.mem ∧ Keep widthRegs start t := by
  obtain ⟨hN0,hN⟩ := hs.G
  refine WP.mono (VG.Proof.MlDsa.AArch64.Arith.wp_countdown (by omega_arith) hN0
    (WidthInv signed b d c start.mem input out B start)
    (fun i hi s h _=>width_step signed b d c hs hc4 ht start input out V B hin hout hsep hv hvalues hbytes hi h)
    (s:=s) ?_ h15) fun t h=>?_
  · exact ⟨by simpa only [Nat.mul_zero,VG.Proof.MlKem.AArch64.ptr_zero] using h0,
      by simpa only [Nat.mul_zero,VG.Proof.MlKem.AArch64.ptr_zero] using h2,
      by intro j hj;simp only [Nat.mul_zero] at hj;omega_arith,
      by rw [hm];exact Frame.refl _ _,hk,hc⟩
  · exact ⟨by simpa only [hs.bN] using h.bytes,h.frame,h.keep⟩

end
end VG.Proof.MlDsa.AArch64.Optimized.KeygenPack

end

/-! ## From `KeygenPackWidthBytes.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.Pack
open VG.Proof.MlDsa.AArch64.Pack (Shape vals vals_lt vals_getD)
open VG.Proof.MlKem (digits take_drop_eq bytesAt_eq!)
open VG.Proof.MlKem.AArch64 (Keep)

theorem packed_group (F : BitVec 32 → Nat) (m : Mem) (input : Addr)
    (d c : Nat) (hs : Shape d c (d*c/8)) (hV : ∀j<256,F (coeffAt m input j)<2^d)
    {i j : Nat} (hi : i<256/c) (hj : j<d*c/8) :
    byteOf (digits d ((List.range c).map fun k=>F (coeffAt m input (c*i+k)))) j=
      (bitsToBytes (fieldBits d (vals F m input)))[d*c/8*i+j]! := by
  obtain ⟨hc,hb⟩ := hs.group hi
  rw [pack_group (c:=c) (by have := hs.d1;omega_arith) hs.dc (by simp) (vals_lt hV) hj (by omega_arith),
    take_drop_eq _ 0 (by simp;omega_arith)]
  apply congrArg (fun L=>BitVec.ofNat 8 (digits d L/2^(8*j)))
  apply List.map_congr_left
  intro k hk
  symm
  exact vals_getD F m input (by have := List.mem_range.mp hk;omega_arith)

theorem width_loop_bytes (signed : Bool) (b d c : Nat) (hs : Shape d c (d*c/8)) (hc4 : c%4=0)
    (ht : TailWidth (d*c/8)) (start : State) (input out : Addr) (F : BitVec 32 → Nat)
    (hin : polyRegion input ∈ start.rd++start.wr) (hout : (⟨out,32*d⟩:Region)∈start.wr)
    (hsep : (polyRegion input).Disjoint ⟨out,32*d⟩)
    (hv : ∀j<256,F (coeffAt start.mem input j)<2^d)
    (hvalues : ∀j<256,inputValue signed b start.mem input j=BitVec.ofNat 64 (F (coeffAt start.mem input j)))
    {s : State} (h0 : s.gpr .x0=input) (h2 : s.gpr .x2=out)
    (hm : s.mem=start.mem) (hk : Keep widthRegs start s)
    (hc : signed=true → Constants b s) (h15 : s.gpr .x15=BitVec.ofNat 64 (256/c)) :
    WP isa (.loop (.block (widthBody signed b d c)) (.nonzero .x .x15)) s fun t=>
      VG.Spec.Sha3.bytesAt t.mem out (32*d)=bitsToBytes (fieldBits d (vals F start.mem input)) ∧
      Frame [⟨out,32*d⟩] start.mem t.mem ∧ Keep widthRegs start t := by
  refine WP.mono (width_loop signed b d c hs hc4 ht start input out
    (fun j=>F (coeffAt start.mem input j))
    (fun j=>(bitsToBytes (fieldBits d (vals F start.mem input)))[j]!)
    hin hout hsep hv hvalues (fun i hi j hj=>packed_group F start.mem input d c hs hv hi hj)
    h0 h2 hm hk hc h15) fun t ⟨hb,hf,hk⟩=>?_
  exact ⟨bytesAt_eq! (pack_length d _ (by simp)) hb,hf,hk⟩

end VG.Proof.MlDsa.AArch64.Optimized.KeygenPack

end

/-! ## From `KeygenPackWidth.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.Pack
open VG.Proof.MlDsa.AArch64.Pack (Shape vals)
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Impl.MlDsa.AArch64.Optimized.KeygenPack

theorem counter_ok (n : Nat) (hn : n<2^16) (s : State) :
    WP isa (.block [.movz .x .x15 (BitVec.ofNat 16 n) 0]) s fun t=>
      ((t.gpr .x15=BitVec.ofNat 64 n ∧ t.mem=s.mem) ∧ Keep [.x15] s t) ∧ t.v=s.v := by
  apply VG.Proof.MlKem.AArch64.WP.keepV (by rfl)
  refine VG.Proof.MlDsa.AArch64.Arith.WP.keep _ ?_ (by rfl) (hv:=rfl)
  arun
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn]

theorem width_ok (signed : Bool) (b d c : Nat) (hs : Shape d c (d*c/8)) (hc4 : c%4=0)
    (ht : TailWidth (d*c/8)) (s : State) (F : BitVec 32 → Nat)
    (hin : polyRegion (s.gpr .x0) ∈ s.rd++s.wr)
    (hout : (⟨if signed then s.gpr .x3 else s.gpr .x2,32*d⟩:Region)∈s.wr)
    (hsep : (polyRegion (s.gpr .x0)).Disjoint ⟨if signed then s.gpr .x3 else s.gpr .x2,32*d⟩)
    (hv : ∀j<256,F (coeffAt s.mem (s.gpr .x0) j)<2^d)
    (hvalues : ∀j<256,inputValue signed b s.mem (s.gpr .x0) j=BitVec.ofNat 64 (F (coeffAt s.mem (s.gpr .x0) j))) :
    WP isa (width signed b d c) s fun t=>
      VG.Spec.Sha3.bytesAt t.mem (if signed then s.gpr .x3 else s.gpr .x2) (32*d)=
        bitsToBytes (fieldBits d (vals F s.mem (s.gpr .x0))) ∧
      Frame [⟨if signed then s.gpr .x3 else s.gpr .x2,32*d⟩] s.mem t.mem ∧ Keep widthRegs s t := by
  unfold width
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (setup_ok signed b s) fun a ⟨ka,ma,oa,ca⟩=>?_
  refine WP.mono (counter_ok (256/c) (by have := hs.G;omega_arith) a) fun u ⟨⟨⟨cu,mu⟩,ku⟩,vu⟩=>?_
  have hk : Keep widthRegs s u := (ka.trans ku).mono
  exact width_loop_bytes signed b d c hs hc4 ht s (s.gpr .x0)
    (if signed then s.gpr .x3 else s.gpr .x2) F hin hout hsep hv hvalues
    (by rw [ku.get .x0,ka.get .x0]) (by rw [ku.get .x2,oa]) (mu.trans ma) hk
    (fun h=>⟨by rw [vu];exact (ca h).bias,by rw [vu];exact (ca h).modulus⟩) cu

end VG.Proof.MlDsa.AArch64.Optimized.KeygenPack

end

end

end

/-! ### `MlDsa.AArch64.Optimized.KeygenPackVerify`, which only this module used -/

section

/-! ## From `KeygenPackTiming.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
open VG VG.AArch64
open VG.Proof.MlDsa.AArch64.Pack
open VG.Impl.MlDsa.AArch64.Optimized.KeygenPack
open VG.Proof.MlKem.AArch64 (agree_of)

theorem signed_ct : ConstantTime isa bitPackK.pre bitPackK.pub signed :=
  VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.x0,.x3,.x4])
    (fun _ _ _ _ ⟨h0,h3,h4,hsp⟩=>agree_of hsp (by simp [h0,h3,h4])) (by taint_decide)

end VG.Proof.MlDsa.AArch64.Optimized.KeygenPack

end

/-! ## From `KeygenPackVerify.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Pack
open VG.Impl.MlDsa.AArch64.Optimized.KeygenPack
open VG.Proof.MlKem.AArch64 (abi_of)

theorem signed_verified_of_wp
    (hwp : ∀{s:State},bitPackK.pre s → WP isa signed s (fun t=>bitPackK.post s t)) :
    Verified AArch64.target signed (bitPackContract AArch64.abi) := by
  have hcorrect : ∀s,bitPackK.pre s → ∃tr t,Exec isa signed s tr t ∧ abiPreserved s t ∧ bitPackK.post s t := by
    intro s hs
    obtain ⟨tr,t,he,hp⟩ := hwp hs
    exact ⟨tr,t,he,abi_of rfl (by lit_decide) he,hp⟩
  exact Verified.of_correct hcorrect signed_ct
    { pre := by sig_implies_pre [bitPackContract,bitPackSig,bitPackK,AArch64.abi,AArch64.argRegs]
      post := by sig_implies_post [bitPackContract,bitPackSig,bitPackK,AArch64.abi,AArch64.argRegs]
      pub := by sig_implies_pub [bitPackContract,bitPackSig,bitPackK,AArch64.abi,AArch64.argRegs]
      sat := VG.Proof.MlDsa.AArch64.Pack.bitPack_verified.2.2 }

end VG.Proof.MlDsa.AArch64.Optimized.KeygenPack

end

end

end

/-! ### `MlDsa.AArch64.Optimized.KeygenPackDispatch`, which only this module used -/

section

/-! ## From `KeygenPackWidthContracts.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.Pack
open VG.Proof.MlDsa.AArch64.Pack
open VG.Proof.MlKem.AArch64 (Only)

theorem signed_width_wp {s₀ s : State} (hp : bitPackK.pre s₀) (ho : Only [.x9] s₀ s)
    {B d c : Nat} (hs : Shape d c (d*c/8)) (hc4 : c%4=0) (ht : TailWidth (d*c/8))
    (hB : wArg s₀ .x2=B) (hd : bitlen (wArg s₀ .x1+wArg s₀ .x2)=d) :
    WP isa (Impl.MlDsa.AArch64.Optimized.KeygenPack.width true B d c) s
      (fun t=>bitPackK.post s₀ t) := by
  obtain ⟨hrd,hwr,hsep,hab,hlen,hred,hbnd⟩ := hp
  have hc := bp_cases hab hlen
  have hq : q=8380417 := rfl
  have hB19 : B≤2^19 := by omega
  rw [hd] at hlen
  refine WP.mono (width_ok true B d c hs hc4 ht s (bpVal B) ?_ ?_ ?_ ?_ ?_) fun t ⟨hbytes,_,_⟩=>?_
  · rw [ho.get .x0,ho.rd,ho.wr,hrd]
    exact List.mem_append_left _ (List.mem_singleton_self _)
  · rw [ho.get .x3,ho.wr,hwr,hlen]
    exact List.mem_singleton_self _
  · simpa only [ho.get .x0,ho.get .x3,hlen,↓reduceIte] using hsep
  · intro i hi
    rw [ho.mem,ho.get .x0]
    obtain ⟨h₁,h₂⟩ := hbnd i hi
    rw [hB] at h₂
    have hx := hred i hi
    rw [bpVal,←BitVec.ofNat_toNat,subModQ_toNat (by omega_using [hq, hB19]) hx,
      ←sub_modPm hx (by omega_using [hq, hB19]) h₂,←hd,hB]
    exact lt_bitlen (sub_modPm_le h₁ h₂)
  · intro i hi
    simpa only [fieldValueNat,↓reduceIte] using inputValue_nat true B s.mem (s.gpr .x0) i
      (by omega_using [hq, hB19]) (by rw [ho.mem,ho.get .x0];exact hred i hi)
  · change VG.Spec.Sha3.bytesAt t.mem (s₀.gpr .x3) (s₀.gpr .x4).toNat=bitPack _ _ _
    simp only [↓reduceIte,ho.get .x3,ho.get .x0,ho.mem] at hbytes
    rw [hlen,hbytes,bitPack_eq,bitPack_vals hred (by omega_using [hc, hq]) (fun i hi=>(hbnd i hi).2),hd,hB]

end VG.Proof.MlDsa.AArch64.Optimized.KeygenPack

end

/-! ## From `KeygenPackDispatch.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Pack
open VG.Proof.MlKem.AArch64 (Only)
open VG.Impl.MlDsa.AArch64.Optimized.KeygenPack

theorem signed_wp {s₀ : State} (hp : bitPackK.pre s₀) :
    WP isa signed s₀ (fun t=>bitPackK.post s₀ t) := by
  have hcases := bp_cases hp.2.2.2.1 hp.2.2.2.2.1
  unfold signed
  refine sel_ok (by decide) (fun s₁ o₁ h₁=>?_) (fun s₁ o₁ h₁=>?_) (s:=s₀)
  · exact signed_width_wp hp o₁ (B:=131072) (d:=18) (c:=4)
      ⟨by decide,by decide,rfl,by decide,by decide,rfl,rfl⟩ (by decide)
      (.inr (.inr (.inl rfl))) (by omega_using [hcases, h₁]) (by omega_using [hcases, h₁])
  refine sel_ok (by decide) (fun s₂ o₂ h₂=>?_) (fun s₂ o₂ _=>?_)
  · rw [o₁.get .x4] at h₂
    exact signed_width_wp hp (o₁.trans o₂).mono (B:=524288) (d:=20) (c:=4)
      ⟨by decide,by decide,rfl,by decide,by decide,rfl,rfl⟩ (by decide)
      (.inr (.inr (.inr (.inl rfl)))) (by omega_using [hcases, h₂]) (by omega_using [hcases, h₂])
  · have o : Only [.x9] s₀ s₂ := (o₁.trans o₂).mono
    have e : bitPackK.pre s₂ := by
      simpa only [bitPackK,wArg,o.get .x0,o.get .x1,o.get .x2,o.get .x3,o.get .x4,o.mem,o.rd,o.wr] using hp
    refine WP.mono (bp_wp e) fun t ht=>?_
    simpa only [bitPackK,wArg,o.get .x0,o.get .x1,o.get .x2,o.get .x3,o.get .x4,o.mem] using ht

end VG.Proof.MlDsa.AArch64.Optimized.KeygenPack

end

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Optimized.KeygenPack

theorem signed_verified : Verified AArch64.target signed (bitPackContract AArch64.abi) :=
  signed_verified_of_wp signed_wp

end VG.Proof.MlDsa.AArch64.Optimized.KeygenPack
