module

public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.JointFixedSource
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TComb
public import VerifiedGarbage.Proof.Weierstrass.CombW
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Layout
import VerifiedGarbage.Proof.Ecdsa.AArch64.CombLays
import VerifiedGarbage.Proof.Weierstrass.JacAdd
import VerifiedGarbage.Proof.Ecdsa.AArch64.Stages
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Ecdh.AArch64.Peer
import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombPublic
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.P521.GTable9Shape

@[expose] public section
namespace VG.Proof.Ecdsa.Verify.AArch64.P521.Joint
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdh.AArch64 VG.Proof.Weierstrass.AArch64
open VG.Proof.Weierstrass Spec.Weierstrass
/-- Every other element of a list, from the first: its `i`-th is the list's `2 i`-th. -/
theorem odds_getD {α : Type} (d : α) : ∀ (l : List α) (i : Nat), (P521Joint.odds l).getD i d = l.getD (2 * i) d
  | [], i => by simp [P521Joint.odds]
  | [a], 0 => rfl
  | [a], i + 1 => by simp [P521Joint.odds, Nat.mul_add]
  | a :: b :: l, 0 => rfl
  | a :: b :: l, i + 1 => by simpa [P521Joint.odds, Nat.mul_add] using odds_getD d l i

theorem odds_length {α : Type} : ∀ l : List α, (P521Joint.odds l).length = (l.length + 1) / 2
  | [] => by simp [P521Joint.odds]
  | [a] => by simp [P521Joint.odds]
  | a :: b :: l => by simp only [P521Joint.odds, List.length_cons, odds_length l]; omega

theorem gpoints_rows : ∀ j < 1, (P521Joint.gpoints.getD j []).length = 128 := fun j hj => by
  rw [show j = 0 by omega]
  exact (odds_length _).trans (by rw [Proof.P521.p521G9_rows 0 (by decide)])

theorem gwords_length : P521Joint.gwords.length = 2304 :=
  tcombWords_length (n := 9) (R := p521.R) (p := p521.C.p) (H := 128) (J := 1) rfl gpoints_rows

namespace FixedGenerator
theorem coordinates (hc : CfgOk p521)
    {s : State} {T : Addr} (ht : TblMem s T P521Joint.gwords)
    (a : Nat) (ha : 1≤a) (ha32 : a≤128) :
    wordsVal s.mem (T+BitVec.ofNat 64 (144*(a-1))) 0 9=p521.mont (combAt Impl.P521.p521G9 0 (2*a-2)).1 ∧
    wordsVal s.mem (T+BitVec.ofNat 64 (144*(a-1))) 72 9=p521.mont (combAt Impl.P521.p521G9 0 (2*a-2)).2 := by
  have e : combAt P521Joint.gpoints 0 (a-1) = combAt Impl.P521.p521G9 0 (2*a-2) := by
    rw [show 2*a-2 = 2*(a-1) from by omega_using []]; exact odds_getD _ _ _
  have he := tbl_entry (n:=9) (R:=p521.R) (p:=p521.C.p) (H:=128) (J:=1)
    ht rfl gpoints_rows (j:=0) (m:=a-1) (by decide) (by omega)
    (by rw [e]; exact Nat.lt_trans (mont_lt hc _) (by decide +kernel)) (by rw [e]; exact Nat.lt_trans (mont_lt hc _) (by decide +kernel))
  simp only [Nat.zero_mul,BitVec.add_zero,Nat.reduceMul,e] at he
  rw [wordsVal_addr,wordsVal_addr,Nat.add_zero]
  exact he

/-- Entry `a - 1` of the table: `[2 a - 1]G`, its coordinates below `p`. -/
theorem entry (hc : CfgOk p521) (hC : Law p521.C)
    (hT : CombOkW p521.C 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start)
    {s : State} {T : Addr} (ht : TblMem s T P521Joint.gwords) (a : Nat) (ha : 1≤a) (ha128 : a≤128) :
    (wordsVal s.mem (T+BitVec.ofNat 64 (144*(a-1))) 0 9<p521.C.p ∧ wordsVal s.mem (T+BitVec.ofNat 64 (144*(a-1))) 72 9<p521.C.p) ∧
    InvJ p521.C
      (toM p521.C.p (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2 (64*9)) (wordsVal s.mem (T+BitVec.ofNat 64 (144*(a-1))) 0 9))
      (toM p521.C.p (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2 (64*9)) (wordsVal s.mem (T+BitVec.ofNat 64 (144*(a-1))) 72 9)) 1 (mul (2*a-1) (G p521.C)) := by
  rw [(coordinates hc ht a ha ha128).1,(coordinates hc ht a ha ha128).2]
  refine ⟨⟨mont_lt hc _,mont_lt hc _⟩,?_⟩
  have hx := toM_cmont hc.toBaseCfgOk (combAt Impl.P521.p521G9 0 (2*a-2)).1
  have hy := toM_cmont hc.toBaseCfgOk (combAt Impl.P521.p521G9 0 (2*a-2)).2
  have radix : (2^(64*p521.n):Nat)=(@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2 (64*9)) := by decide +kernel
  rw [radix] at hx hy
  rw [hx,hy]
  have hp := hT.entry 0 (by decide) (2*a-2) (by omega_using [ha128])
  simp only [Nat.mul_zero,Nat.pow_zero,Nat.mul_one,show 2*a-2+1=2*a-1 from by omega_using [ha]] at hp
  rw [hp]
  exact InvJ.affine hC _ _

theorem of_table (hc : CfgOk p521) (hC : Law p521.C)
    (hT : CombOkW p521.C 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start)
    {s : State} {T base : Addr} (ht : TblMem s T P521Joint.gwords)
    (hout : ∀ i<P521Joint.gwords.length,∀ b<8,
      8192≤ofs base (T+BitVec.ofNat 64 (8*i)+BitVec.ofNat 64 b))
    (hsym : s.syms "VG_P521_GTAB"=T) :
    FixedGenerator p521.C base 8192 (G p521.C) T s := by
  have hlen := gwords_length
  refine ⟨hsym,?_,?_,?_,?_⟩
  · intro a ha ha32 i hi
    rw [Offset.add_add]
    obtain ⟨r,hr,hreg⟩ := ht.rd
    exact ⟨r,hr,Region.contains_off hreg (by rw [hlen]; omega_using [ha32, hi])⟩
  · intro a ha ha32 i hi b hb
    rw [Offset.add_add T (144*(a-1)) (8*i)]
    have hd : 144*(a-1)+8*i=8*(18*(a-1)+i) := by omega_using []
    rw [hd]
    exact hout _ (by rw [hlen]; omega_using [ha32, hi]) b hb
  · intro a ha ha32
    exact (entry hc hC hT ht a ha (by omega)).1
  · intro a ha ha32
    exact (entry hc hC hT ht a ha (by omega)).2

theorem of_pre (hc : CfgOk p521) (hC : Law p521.C)
    (hT : CombOkW p521.C 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start)
    {s : State} {T base : Addr} (ht : TblPreW (size p521) P521Joint.gwords s T base)
    (hsym : s.syms "VG_P521_GTAB"=T) :
    FixedGenerator p521.C base 8192 (G p521.C) T s := by
  obtain ⟨hm,ho⟩ := tbl_of ht rfl (Unch.refl _ _ _)
  exact of_table hc hC hT hm ho hsym

end FixedGenerator
end VG.Proof.Ecdsa.Verify.AArch64.P521.Joint
