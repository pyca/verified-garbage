module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.CachedVerify
public import VerifiedGarbage.Proof.MlDsa.AArch64.Message.VerifyCall
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.RootedCachedVerifyPre
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedSat
public import VerifiedGarbage.Spec.MlDsa.CachedVerify
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.CachedVerifyCT
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.CachedVerifyCorrect
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.CachedVerifyPre
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseTableWords
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.TableWords
import VerifiedGarbage.Proof.MlDsa.Verify.Bounds
import VerifiedGarbage.Proof.MlKem.Mem


/-! ## MlDsa.AArch64.Optimized.CachedVerifyVerified -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.CachedVerify
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Optimized
open VG.Impl.MlDsa.AArch64.Message
open VG.Proof.MlDsa.Message
open VG.Proof.MlDsa.AArch64.Message
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- An explicit satisfiability witness stores a valid digest away from the key. -/
def satMem (p : Params) : Mem := fun a =>
  if 0x8000 ≤ a.toNat ∧ a.toNat < 0x8040 then
    (pkTr (bytesAt (fun _ => 0) 0x1000 p.pkLen)).getD (a.toNat - 0x8000) 0
  else 0

theorem satMem_key {p : Params} (hp : p.pkLen < 0x7000) :
    bytesAt (satMem p) 0x1000 p.pkLen = bytesAt (fun _ => 0) 0x1000 p.pkLen := by
  apply Proof.MlKem.bytesAt_congr
  intro i hi
  have he : ((0x1000 : Addr) + BitVec.ofNat 64 i).toNat = 0x1000 + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega_using [hp, hi]
  simp only [satMem, he]
  split
  · rename_i h; omega
  · rfl

theorem satMem_digest {p : Params} (hp : p.pkLen < 0x7000) :
    bytesAt (satMem p) 0x8000 64 = pkTr (bytesAt (satMem p) 0x1000 p.pkLen) := by
  rw [satMem_key hp]
  have hl : (pkTr (bytesAt (fun _ => 0) 0x1000 p.pkLen)).length = 64 := Proof.MlDsa.Verify.H_length _ _
  apply Proof.MlKem.bytesAt_eq hl
  intro i hi
  have he : ((0x8000 : Addr) + BitVec.ofNat 64 i).toNat = 0x8000 + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega_using [hi]
  simp only [satMem, he, show 0x8000 ≤ 0x8000 + i ∧ 0x8000 + i < 0x8040 by omega_using [hi], true_and, ite_true,
    Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega_using [hl, hi]), Option.getD_some]

def verifySat (p : Params) : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 0x3000 | .x3 => 0x3100 | .x5 => 0x3200 | .x6 => 0x10000 | .x7 => 0x8000
    | _ => 0
  sp := 0x80000
  mem := satMem p
  rd := [⟨0x1000, p.pkLen⟩, ⟨0x3000, 0⟩, ⟨0x3100, 0⟩, ⟨0x3200, p.sigLen⟩, ⟨0x8000, 64⟩]
  wr := [⟨0x10000, mScrLen p⟩]

end VG.Proof.MlDsa.AArch64.Optimized.CachedVerify

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.RootedCachedVerify
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Message
open VG.Proof.MlDsa.AArch64.Message
open VG.Proof.MlDsa.AArch64.Sign (StaticRoots signRootConsts Ok3)
open VG.Spec.Sha3 (bytesAt)

theorem cachedPre_spec {p : Params} {s : State} (h : CachedPre p s) :
    (verifyMessageCachedContract p (abi.withConsts signRootConsts) 48).pre s := by
  sig_pre [verifyMessageCachedContract,verifyMessageCachedSig,abi,argRegs,Abi.withConsts,
    Sign.signRootConsts_eq,Abi.constRegions,Abi.constsHeld,
    TableConstants.staticNttWords_length,InverseTable.expandedWords_length,stackBelow,
    List.range,List.range.loop]
  refine ⟨h.sp,?_,h.roots.forward.held,h.roots.inverse.held,h.roots.forward.fit,
    h.roots.forward.writable,h.roots.forward.stack,h.roots.inverse.fit,
    h.roots.inverse.writable,h.roots.inverse.stack,h.roots.forward.aligned,h.roots.inverse.aligned,?_,h.wr,
    h.pkScr,h.msgScr,h.ctxScr,h.sigScr,h.trScr.symm,
    h.stkPk,h.stkMsg,h.stkCtx,h.stkSig,h.stkScr,h.stkTr,
    h.nPk,h.nMsg,h.nCtx,h.nSig,h.nScr,h.nTr,h.digest⟩
  · rw [h.rd];rfl
  · rw [h.rd];rfl

/-- The registers, stack and regions of a witness without the digest; with
both root tables (`verifySatWith`), it gives the tables' facts that `roots`
needs (`verifySatWith_roots`). -/
def baseSat (p : Params) : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 0x3000 | .x3 => 0x3100 | .x5 => 0x3200 | .x6 => 0x10000
    | _ => 0
  sp := 0x80000
  mem _ := 0
  rd := [⟨0x1000,p.pkLen⟩,⟨0x3000,0⟩,⟨0x3100,0⟩,⟨0x3200,p.sigLen⟩]
  wr := [⟨0x10000,mScrLen p⟩]

def verifySatWith (p : Params) (m : Mem) : State :=
  { baseSat p with
    mem := m
    syms := fun name=>if name="VG_MLDSA_NTT_EXPANDED" then 1048576 else 1052480
    rd := (baseSat p).rd++[⟨1048576,3904⟩,⟨1052480,3904⟩] }

theorem verifySatWith_roots (p : Params) (hp : Ok3 p) (m : Mem)
    (hf : ∀j<488,m.readW (1048576+BitVec.ofNat 64 (8*j)) 64=
      Impl.MlDsa.AArch64.Optimized.Ntt.staticNttWords.getD j 0)
    (hi : ∀j<488,m.readW (1052480+BitVec.ofNat 64 (8*j)) 64=
      Impl.MlDsa.AArch64.Optimized.Inverse.expandedWords.getD j 0) :
    StaticRoots 48 (verifySatWith p m) := by
  refine ⟨⟨hf,by dsimp [verifySatWith]; decide,?_,?_,?_,by dsimp [verifySatWith]; try decide⟩,
    ⟨hi,by dsimp [verifySatWith]; decide,?_,?_,?_,by dsimp [verifySatWith]; try decide⟩⟩
  · apply Covers.one
    exact ⟨⟨1048576,3904⟩,by simp [verifySatWith],Region.contains_self _ _⟩
  · rcases hp with rfl|rfl|rfl
    all_goals dsimp [verifySatWith,baseSat]
    all_goals simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq]
    all_goals exact Region.disjoint_of_sep (by decide +kernel)
  · exact Region.disjoint_of_sep (by dsimp [verifySatWith,baseSat]; decide)
  · apply Covers.one
    exact ⟨⟨1052480,3904⟩,by simp [verifySatWith],Region.contains_self _ _⟩
  · rcases hp with rfl|rfl|rfl
    all_goals dsimp [verifySatWith,baseSat]
    all_goals simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq]
    all_goals exact Region.disjoint_of_sep (by decide +kernel)
  · exact Region.disjoint_of_sep (by dsimp [verifySatWith,baseSat]; decide)

def tableMem : Mem := (Sign.optimizedSignSat mlDsa44).mem

def satMem (p : Params) : Mem := fun a=>
  if a.toNat<1048576 then CachedVerify.satMem p a else tableMem a

def verifySat (p : Params) : State :=
  { CachedVerify.verifySat p with
    mem:=satMem p
    syms:=fun nm=>if nm="VG_MLDSA_NTT_EXPANDED" then 1048576 else 1052480
    rd:=(CachedVerify.verifySat p).rd++[⟨1048576,3904⟩,⟨1052480,3904⟩] }

private theorem satMem_low (p : Params) (a : Addr) (n : Nat) (ha : a.toNat+n≤1048576) :
    bytesAt (satMem p) a n=bytesAt (CachedVerify.satMem p) a n := by
  apply Proof.MlKem.bytesAt_congr
  intro i hi
  have e : (a+BitVec.ofNat 64 i).toNat=a.toNat+i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    have := a.isLt
    omega_using [ha, hi]
  have hh : a.toNat+i<1048576 := by omega_using [ha, hi]
  simp only [satMem,e,hh,ite_true]

private theorem satMem_high (p : Params) (a : Addr) (ha : 1048576≤a.toNat) (hb : a.toNat+8≤2^64) :
    (satMem p).readW a 64=tableMem.readW a 64 := by
  apply Mem.readW_congr
  intro i hi
  have e : (a+BitVec.ofNat 64 i).toNat=a.toNat+i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega_using [hb, hi]
  have hh : ¬a.toNat+i<1048576 := by omega_using [ha]
  simp only [satMem,e,hh,ite_false]

private theorem roots (p : Params) (hp : Ok3 p) : StaticRoots 48 (verifySat p) := by
  have src := (Sign.staticRoots_entry (by decide +kernel) (Sign.optimizedSign_sat (.inl rfl))).2
  have heldF : ∀j<488,(satMem p).readW (1048576+BitVec.ofNat 64 (8*j)) 64=
      Impl.MlDsa.AArch64.Optimized.Ntt.staticNttWords.getD j 0 := by
    intro j hj
    rw [satMem_high p _ (by bv_omega) (by bv_omega)]
    exact src.forward.held j hj
  have heldI : ∀j<488,(satMem p).readW (1052480+BitVec.ofNat 64 (8*j)) 64=
      Impl.MlDsa.AArch64.Optimized.Inverse.expandedWords.getD j 0 := by
    intro j hj
    rw [satMem_high p _ (by bv_omega) (by bv_omega)]
    exact src.inverse.held j hj
  have h := verifySatWith_roots p hp (satMem p) heldF heldI
  refine ⟨⟨h.forward.held,h.forward.fit,?_,h.forward.writable,h.forward.stack,h.forward.aligned⟩,
    ⟨h.inverse.held,h.inverse.fit,?_,h.inverse.writable,h.inverse.stack,h.inverse.aligned⟩⟩
  · apply Covers.one
    exact ⟨⟨1048576,3904⟩,by simp [verifySat],Region.contains_self _ _⟩
  · apply Covers.one
    exact ⟨⟨1052480,3904⟩,by simp [verifySat],Region.contains_self _ _⟩

private theorem base_pre (p : Params) (hp : Ok3 p) :
    (verifyMessageCachedContract p abi 48).pre (CachedVerify.verifySat p) := by
  rcases hp with rfl|rfl|rfl <;>
    sig_pre [verifyMessageCachedContract,verifyMessageCachedSig,abi,argRegs,List.range,List.range.loop] <;> sig_and_intros
  all_goals first
    | exact CachedVerify.satMem_digest (by decide)
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)

theorem verify_sat {p : Params} (hp : Ok3 p) :
    (verifyMessageCachedContract p (abi.withConsts signRootConsts) 48).pre (verifySat p) := by
  have h := CachedVerify.cachedPre_of (base_pre p hp)
  apply cachedPre_spec
  refine ⟨h.sp,rfl,h.wr,h.pkScr,h.msgScr,h.ctxScr,h.sigScr,h.stkPk,h.stkMsg,h.stkCtx,
    h.stkSig,h.stkScr,h.nPk,h.nMsg,h.nCtx,h.nSig,h.nScr,h.trScr,h.stkTr,h.nTr,?_,roots p hp⟩
  change bytesAt (satMem p) 0x8000 64=pkTr (bytesAt (satMem p) 0x1000 p.pkLen)
  rw [satMem_low p _ _ (by decide),satMem_low p _ _ (by rcases hp with rfl|rfl|rfl <;> decide)]
  exact h.digest

end VG.Proof.MlDsa.AArch64.Optimized.RootedCachedVerify
