module

public import VerifiedGarbage.Impl.Dsa.Arm.ProbablePrime
public import VerifiedGarbage.Impl.RsaKeyGen.Arm.Candidate
public import VerifiedGarbage.Proof.Dsa.Arm.Prime.Base
public import VerifiedGarbage.Proof.Dsa.Arm.Prime.St
public import VerifiedGarbage.Proof.Dsa.Arm.Prime.TaintD
public import VerifiedGarbage.Proof.Framework.PowLit
public import VerifiedGarbage.Proof.RsaKeyGen.Arm.Key.Inv
import VerifiedGarbage.Proof.Dsa.Arm.Prime.Vals
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Rsa.Arm.CvLoad
import VerifiedGarbage.Proof.Rsa.Arm.InverseCT
import VerifiedGarbage.Proof.Rsa.Octets
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Key.St
meta import VerifiedGarbage.Impl.RsaKeyGen.Arm.Candidate
meta import VerifiedGarbage.Proof.Dsa.Arm.Prime.St
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.RegionsSub

/-! ### `Dsa.Arm.Prime.Inv`, which the modules that import this one used -/

section

/-! # A candidate on ARMv7: differences and inverses as pieces

`sub3` (`St.psub3`), and `invOf a m` (`St.pinv`): from `(a, m, 1, 0)`,
`inverse` modulo the odd `m > 1` leaves `ivr W a m` in arrays 0–3
(`Proof/RsaKeyGen/Arm/Key/Inv.lean`).
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP sub32 sub32_of)
open VG.Proof.RsaKeyGen.Arm.Key (ivr ivr_spec copy1M_taint copy3Zero_taint subNM_taint)

section
variable {P : CP} {E : State → Prop} {A : State → Nat → Nat} {L : List Nat} {V : State → Nat → Nat}
  {LS : List Nat}

/-- `sub3 o a b`: `[o] := [a] − [b]` modulo `2^(32 W)`. -/
theorem St.psub3 {o a b : Nat} (cert : Cert (sub3 o a b)) (ho : o < nArr) (ha : a ∈ L) (hb : b ∈ L) (hoa : o ≠ a)
    (hob : o ≠ b) :
    VP (St P E A L V LS) (sub3 o a b) (St P E (fun σ => upd (A σ) o (sub32 P.W (A σ a) (A σ b))) (o :: L) V LS) :=
  VP.kv cert (fun _ _ h => h.2.2) fun σ s ⟨e, h, hw⟩ =>
    WP.mono (sub3_ok hw ho (h.live_lt a ha) (h.live_lt b hb) (by decide) hoa hob) fun t ⟨ht, k, v, bo, r⟩ => by
      obtain ⟨e1, -⟩ := sub32_of (val32_lt _ _ _ _) (val32_lt _ _ _ _) v bo
      have ea : val32 s.mem (State.addr P.B) (arr P.W a) P.W = A σ a := h.arrs a ha
      have eb : val32 s.mem (State.addr P.B) (arr P.W b) P.W = A σ b := h.arrs b hb
      simp only [num, ea, eb] at e1
      exact ⟨e, h.write1 k ho (by simp) r.sp r.rd r.wr e1 (by simp), ht⟩

end

end VG.Proof.Dsa.Arm.Prime

end

end

/-! # A candidate on ARMv7: the taint analysis of `gcd(c − 1, e)` -/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate
open VG.Impl.RsaKeyGen.Arm.Key (isOne)

theorem subCm1_taint : Cert (sub3 aCm1 aC aOne) := ⟨_, by taint_decide⟩
end VG.Proof.Dsa.Arm.Prime

end

/-! # A candidate on ARMv7: the working space and the candidate (`loadC_vp`)

From the start of the body (`Bk`), once `rand` has `out_len` octets: every
array zeroed, the candidate `c` read and its bits set, the constants 1 and
2, and `used := out_len`: the stage `S0`.
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Impl.RsaKeyGen.Arm.Key (setWd)

/-- The arrays after the loads and the constants. -/
def A0 (P : CP) (σ : State) : Nat → Nat := upd (upd (upd (fun _ => 0) aC (cv P σ)) aOne 1) aTwo 2

abbrev L0 : List Nat := [aTwo, aOne, aC, aZero, aBnd]

/-- The header words after the candidate: no octets read. -/
def V0 (_P : CP) : Nat → Nat := upd (fun _ => 0) sUsed 0

/-- The first stage, after the candidate. -/
abbrev S0 (P : CP) (E : State → Prop) : State → State → Prop := St P E (A0 P) L0 (fun _ => V0 P) [sUsed]

section
variable {P : CP}

theorem setupC_vp {E : State → Prop} :
    VP (fun σ s => E σ ∧ Bk P σ s) (.block setupC) (fun σ s => E σ ∧ Bk P σ s ∧ Ws s P.B P.Z P.W nArr ∧
      slot s.mem P.B 16 = P.W ∧ s.gpr .r0 = P.B + BitVec.ofNat 32 hdr ∧
      s.gpr .lr = BitVec.ofNat 32 (nArr * (P.W + 2)) ∧ s.gpr .r3 = 0) := by
  rw [setupC_eq]
  refine VP.block_append (G := fun σ s => (E σ ∧ Bk P σ s) ∧ s.gpr .r8 = P.B) ?_
    (VP.block_append (G := fun σ s => ((E σ ∧ Bk P σ s) ∧ s.gpr .r8 = P.B) ∧ s.gpr .r9 = BitVec.ofNat 32 P.L)
      ?_ ?_)
  · show VP _ (.block ([(Reg.r8, aoS)].map fun p => Instr.ldrSp p.1 p.2)) _
    refine VP.ldrSp (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) fun σ s ⟨e, h⟩ => ?_
    · rw [h₁.2.sp, h₁.2.pre.sp, h₂.2.sp, h₂.2.pre.sp]
    · exact h.ldrSp (o := aoS) (by decide) fun t u => WP.block_nil
        ⟨⟨e, h.of_rest (u.rest (ws := [.r8]) (by simp)) u.mem⟩, u.gpr.trans h.pre.aS⟩
  · show VP _ (.block ([(Reg.r9, foL)].map fun p => Instr.ldrSp p.1 p.2)) _
    refine VP.ldrSp (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) fun σ s ⟨⟨e, h⟩, r8⟩ => ?_
    · rw [h₁.1.2.sp, h₁.1.2.pre.sp, h₂.1.2.sp, h₂.1.2.pre.sp]
    · exact h.ldrSp (o := foL) (by decide) fun t u => WP.block_nil
        ⟨⟨⟨e, h.of_rest (u.rest (ws := [.r9]) (by simp)) u.mem⟩, by rw [u.other _ (by decide), r8]⟩,
          u.gpr.trans h.pre.wL⟩
  · refine VP.taint [.r8, .r9] setupTail_taint (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) fun σ s ⟨⟨⟨e, h⟩, r8⟩, r9⟩ => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro r (rfl | rfl)
      · rw [h₁.1.2, h₂.1.2]
      · rw [h₁.2, h₂.2]
    · exact WP.mono (setupTail_ok h r8 r9) fun t ⟨bt, wt, ct, p0, plr, r3⟩ => ⟨e, bt, wt, ct, p0, plr, r3⟩

theorem zero_vp {E : State → Prop} :
    VP (fun σ s => E σ ∧ Bk P σ s ∧ Ws s P.B P.Z P.W nArr ∧ slot s.mem P.B 16 = P.W ∧
      s.gpr .r0 = P.B + BitVec.ofNat 32 hdr ∧ s.gpr .lr = BitVec.ofNat 32 (nArr * (P.W + 2)) ∧
      s.gpr .r3 = 0) VG.Impl.Bignum.Arm.zero (fun σ s => E σ ∧ LS P σ (fun _ => 0) s) := by
  refine VP.taint [.r0, .lr] VG.Proof.RsaKeyGen.Arm.Key.zero_taint (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_)
    fun σ s ⟨e, h, hw, cnt, p0, plr, r3⟩ => WP.mono (zero_ls h hw cnt p0 plr r3) fun t ht => ⟨e, ht⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl)
  · rw [h₁.2.2.2.2.1, h₂.2.2.2.2.1]
  · rw [h₁.2.2.2.2.2.1, h₂.2.2.2.2.2.1]

/-- `[j] :=` the number whose pointer and length are the frame words `o1`
and `o2`. -/
theorem loadArg_vp {o1 o2 j : Nat} {E : State → Prop} {A : State → Nat → Nat} {src : CP → BitVec 32}
    {k : CP → Nat} (cert : LCert j) (hj : j < nArr) (h1 : FwOk o1) (h2 : FwOk o2)
    (hin : ∀ σ, E σ → In P σ → fw σ.mem P o1 = src P ∧ fw σ.mem P o2 = BitVec.ofNat 32 (k P) ∧
      InRegions (σ.rd ++ σ.wr) (State.addr (src P)) (k P) ∧
      (∀ r ∈ P.chg, Region.Disjoint ⟨State.addr (src P), k P⟩ r) ∧
      (src P).toNat + k P ≤ 2 ^ 32 ∧ 0 < k P ∧ k P ≤ P.L) :
    VP (fun σ s => E σ ∧ LS P σ (A σ) s)
      (.seq (.block [.ldrSp .r4 o1, .ldrSp .r6 o2]) (VG.Impl.Rsa.Arm.CrtValues.load j)) (fun σ s => E σ ∧
      LS P σ (upd (A σ) j (Spec.Rsa.os2ip (Spec.Rsa.bytesAt σ.mem (State.addr (src P)) (k P)))) s) := by
  refine VP.seq (G := fun σ s => (E σ ∧ LS P σ (A σ) s) ∧ s.gpr .r4 = src P ∧
    s.gpr .r6 = BitVec.ofNat 32 (k P)) ?_ ?_
  · show VP _ (.block ([(Reg.r4, o1), (Reg.r6, o2)].map fun p => Instr.ldrSp p.1 p.2)) _
    refine VP.ldrSp (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) fun σ s ⟨e, h⟩ => ?_
    · rw [h₁.2.bk.sp, h₁.2.bk.pre.sp, h₂.2.bk.sp, h₂.2.bk.pre.sp]
    · obtain ⟨e1, e2, -⟩ := hin σ e h.bk.pre
      refine h.bk.ldrSp (o := o1) h1 fun s1 u1 => ?_
      have r1 := u1.rest (ws := [.r4]) (by simp)
      have b1 := h.bk.of_rest r1 u1.mem
      refine b1.ldrSp (o := o2) h2 fun t u2 => WP.block_nil ?_
      have r2 := u2.rest (ws := [.r6]) (by simp)
      refine ⟨⟨e, ⟨b1.of_rest r2 u2.mem, (h.ws.rest r1).rest r2, by rw [u2.mem, u1.mem]; exact h.cnt,
        by rw [u2.mem, u1.mem]; exact h.full⟩⟩, by rw [u2.other .r4 (by simp), u1.gpr, e1], by rw [u2.gpr, e2]⟩
  · refine VP.taint _ cert (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) fun σ s ⟨⟨e, h⟩, p4, p6⟩ => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro r (rfl | rfl | rfl | rfl | rfl)
      · rw [h₁.2.1, h₂.2.1]
      · rw [h₁.2.2, h₂.2.2]
      · rw [h₁.1.2.ws.r7, h₂.1.2.ws.r7]
      · rw [h₁.1.2.ws.r8, h₂.1.2.ws.r8]
      · rw [h₁.1.2.ws.r9, h₂.1.2.ws.r9]
    · obtain ⟨-, -, rd, sC, fit, hk, hkL⟩ := hin σ e h.bk.pre
      refine WP.mono (load_okC h.bk h.ws hj rd sC fit hk hkL p4 p6) fun t ⟨bt, wt, k, v, r⟩ => ⟨e, bt, wt, ?_, ?_⟩
      · rw [k.slot (e := 16) (by decide) (by simp)]; exact h.cnt
      · intro i hi
        by_cases e' : i = j
        · subst e'; rw [upd_self, v]
        · rw [upd_ne _ _ e', ← h.full i hi]
          refine k.full (fun x hx ex => e' (by simp at hx; rw [← ex, hx])) (by simp) (h.bk.pre.fit hi)

/-- The stage of the loads, as a stage of the body. -/
theorem LS.st {E : State → Prop} {σ s : State} {A : State → Nat → Nat} {L : List Nat} (h : LS P σ (A σ) s)
    (e : E σ) (hl : ∀ j ∈ L, j < nArr ∧ A σ j < 2 ^ (32 * P.W)) : St P E A L (fun _ _ => 0) [] σ s := by
  refine ⟨e, ⟨h.bk.pre, h.bk.sp, h.bk.rd, h.bk.wr, h.bk.frame, h.cnt, fun j hj => ?_,
    fun _ h => absurd h List.not_mem_nil, fun j hj => (hl j hj).1, fun _ h => absurd h List.not_mem_nil⟩, h.ws⟩
  have f := h.full j (hl j hj).1
  have lt := (hl j hj).2
  rw [← f] at lt ⊢
  exact VG.Proof.Rsa.Arm.CrtValues.val32_low2 lt

/-- The candidate's arrays after its load. -/
def AL (P : CP) (σ : State) : Nat → Nat := upd (fun _ => 0) aC (cv P σ)

/-- `used := 0` and the constants. -/
theorem consts_vp {E : State → Prop} :
    VP (St P E (AL P) [aTwo, aOne, aC, aZero, aBnd] (fun _ _ => 0) []) (.block VG.Impl.Dsa.Arm.ProbablePrime.consts)
      (S0 P E) := by
  unfold VG.Impl.Dsa.Arm.ProbablePrime.consts
  rw [List.append_assoc]
  refine VP.block_append (St.psetS used0_taint (by decide) (by decide) (by decide)) ?_
  refine VP.block_append (l₁ := setWd aOne 0 1) (St.psetWd one_taint (by simp) (by decide) (by decide)
    (by decide) fun σ _ => by simp (config := {decide := true}) only [AL, upd, ↓reduceIte]) ?_
  refine (St.psetWd two_taint (by simp) (by decide) (by decide)
    (by decide) fun σ _ => by simp (config := {decide := true}) only [AL, upd, ↓reduceIte]).mono (fun _ _ h => h)
    fun σ s h => h.mono (fun j hj => ⟨by mem_sub, ?_⟩) fun d hd => ⟨hd, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) only [A0, AL, upd, ↓reduceIte, Nat.zero_add]
  · simp only [List.mem_singleton] at hd; subst hd; simp only [V0, upd_self]

/-- The working space, the candidate, the constants and `used`. -/
theorem loadC_vp {E : State → Prop} :
    VP (fun σ s => E σ ∧ Bk P σ s) (seqs VG.Impl.Dsa.Arm.ProbablePrime.loadC) (S0 P E) := by
  simp only [VG.Impl.Dsa.Arm.ProbablePrime.loadC, seqs]
  refine setupC_vp.seq (zero_vp.seq (VP.assoc ?_))
  refine (loadArg_vp (o1 := aoP) (o2 := aoEl) (A := fun _ _ => 0) (src := fun P => P.cP) (k := fun P => P.len)
    loadC_taint (by decide) (by decide) (by decide) fun σ e h => ⟨h.aP, h.aEl, h.rdC, ?_, h.fC,
      by have := h.sizes; omega_using [this], h.sizes.2.2.2.1⟩).seq ?_
  · intro r hr
    simp only [CP.chg, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact h.sCd.symm
    · exact h.uCd.symm
    · exact h.cdC
    · exact h.cdF.sub_right (Offset.sub_base _ (d := 0) (n := 4) (k := 56) (by decide) |> fun s => by
        simpa only [BitVec.add_zero] using s)
  refine consts_vp.mono (fun σ s ⟨e, h⟩ => h.st e fun j hj => ⟨?_, ?_⟩) (fun _ _ h => h)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> decide
  · have pre := h.bk.pre
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    have := (cv_shape (σ := σ) pre).2.2
    have : 2 ^ (8 * P.L) ≤ 2 ^ (32 * P.W) := Nat.pow_le_pow_right (by decide) (by simp only [CP.W]; omega_using [])
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp (config := {decide := true}) only [AL, upd, ↓reduceIte] <;>
      first | exact Nat.two_pow_pos _ | omega_arith

end

end VG.Proof.Dsa.Arm.Prime

end

/-! # DSA's probable-prime test on ARMv7: the stages before Miller–Rabin

From `S0` (`Load1.lean`): trial division writes the header word `sTr` :=
whether the candidate is obviously composite (`compv`), the stage `S2`; then
`c − 1` into `aCm1`, the stage `S3` from which RSA's exponent setup runs.
RSA's candidate has two more checks between them (too close to `p`, and
`gcd(c − 1, e)`), whose header words `sCl` and `sG` these stages lack.
Loads of arrays on a stage (`St.pload`).
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP sub32 sub32_of)
open VG.Proof.Rsa (b2n)

/-- The header words before trial division. -/
def V1 (P : CP) (_σ : State) : Nat → Nat := V0 P

abbrev L1 : List Nat := [aTwo, aOne, aC, aZero]

/-- Whether the candidate is obviously composite, and the header words after
trial division. -/
def compv (P : CP) (σ : State) : Bool := Spec.RsaKeyGen.obviouslyComposite P.bits (cv P σ)
def V2 (P : CP) (σ : State) : Nat → Nat := upd (V1 P σ) sTr (b2n (compv P σ))

/-- After trial division. -/
abbrev S2 (P : CP) (E : State → Prop) : State → State → Prop := St P E (A0 P) L1 (V2 P) [sTr, sUsed]

abbrev S1 (P : CP) (E : State → Prop) : State → State → Prop := St P E (A0 P) L1 (V1 P) [sUsed]

/-- The arrays after `c − 1`. -/
def A3 (P : CP) (σ : State) : Nat → Nat := upd (A0 P σ) aCm1 (cv P σ - 1)

abbrev L3 : List Nat := [aCm1, aTwo, aOne, aC, aZero]

def V3 (P : CP) (σ : State) : Nat → Nat := V2 P σ

abbrev LS3 : List Nat := [sTr, sUsed]

abbrev S3 (P : CP) (E : State → Prop) : State → State → Prop := St P E (A3 P) L3 (V3 P) LS3

section
variable {P : CP} {E : State → Prop} {A : State → Nat → Nat} {L : List Nat} {V : State → Nat → Nat}
  {LS : List Nat}

/-- `load j`: `[j] :=` the `k` octets at `r4` (`r6 = k`). -/
theorem St.pload {j : Nat} {src : CP → BitVec 32} {k : CP → Nat} (cert : LCert j) (hj : j < nArr)
    (hin : ∀ σ, E σ → In P σ → InRegions (σ.rd ++ σ.wr) (State.addr (src P)) (k P) ∧
      (∀ r ∈ P.chg, Region.Disjoint ⟨State.addr (src P), k P⟩ r) ∧
      (src P).toNat + k P ≤ 2 ^ 32 ∧ 0 < k P ∧ k P ≤ P.L) :
    VP (fun σ s => St P E A L V LS σ s ∧ s.gpr .r4 = src P ∧ s.gpr .r6 = BitVec.ofNat 32 (k P))
      (VG.Impl.Rsa.Arm.CrtValues.load j)
      (St P E (fun σ => upd (A σ) j (Spec.Rsa.os2ip (Spec.Rsa.bytesAt σ.mem (State.addr (src P)) (k P))))
        (j :: L) V LS) := by
  refine VP.taint _ cert (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) fun σ s ⟨⟨e, h, hw⟩, p4, p6⟩ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl | rfl)
    · rw [h₁.2.1, h₂.2.1]
    · rw [h₁.2.2, h₂.2.2]
    · rw [h₁.1.2.2.r7, h₂.1.2.2.r7]
    · rw [h₁.1.2.2.r8, h₂.1.2.2.r8]
    · rw [h₁.1.2.2.r9, h₂.1.2.2.r9]
  · obtain ⟨rd, sC, fit, hk, hkL⟩ := hin σ e h.pre
    refine WP.mono (load_okC h.bk hw hj rd sC fit hk hkL p4 p6) fun t ⟨_, wt, kp, v, r⟩ => ⟨e, ?_, wt⟩
    have hv : num t.mem P.B P.W j = Spec.Rsa.os2ip (Spec.Rsa.bytesAt σ.mem (State.addr (src P)) (k P)) := by
      have lt : Spec.Rsa.os2ip (Spec.Rsa.bytesAt σ.mem (State.addr (src P)) (k P)) < 2 ^ (32 * P.W) := by
        have := VG.Proof.Rsa.lt_of_os2ip (Spec.Rsa.bytesAt σ.mem (State.addr (src P)) (k P))
        rw [bytesAt_length, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul] at this
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by simp only [CP.W]; omega_using [hkL]))
      rw [← v] at lt ⊢
      exact VG.Proof.Rsa.Arm.CrtValues.val32_low2 lt
    exact h.write1 kp hj (by simp) r.sp r.rd r.wr hv (by simp)

end

theorem isa_eq (s : State) : isa.eval .eq s = some s.z := rfl

theorem sub32_val {W a b : Nat} (ha : a < 2 ^ (32 * W)) (hb : b < 2 ^ (32 * W)) :
    sub32 W a b = if a < b then a + 2 ^ (32 * W) - b else a - b := by
  unfold sub32
  split
  · exact Nat.mod_eq_of_lt (by omega_arith)
  · rw [show a + 2 ^ (32 * W) - b = a - b + 2 ^ (32 * W) by omega_arith, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega_using [ha])]

section
variable {P : CP}

theorem toS3 {E : State → Prop} {A : State → Nat → Nat} {L : List Nat} {V : State → Nat → Nat} {LS : List Nat}
    {σ s : State} (h : St P E A L V LS σ s) (hA : ∀ j ∈ L3, j ∈ L ∧ A σ j = A3 P σ j)
    (hV : ∀ d ∈ LS3, d ∈ LS ∧ V σ d = V3 P σ d) : S3 P E σ s :=
  h.mono hA hV

/-- `c − 1`. -/
theorem cm1_vp {E : State → Prop} : VP (S2 P E) (sub3 aCm1 aC aOne) (S3 P E) := by
  refine (St.psub3 subCm1_taint (by decide) (by simp) (by simp) (by decide) (by decide)).mono (fun _ _ h => h)
    fun σ s h => toS3 h (fun j hj => ⟨by mem_sub, ?_⟩) fun d hd => ⟨hd, rfl⟩
  have pre := h.2.1.pre
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · simp (config := {decide := true}) only [A3, A0, upd, ↓reduceIte]
    obtain ⟨hodd, -, hhi⟩ := cv_shape (σ := σ) pre
    have p8 : 2 ^ (8 * P.L) ≤ 2 ^ (32 * P.W) := Nat.pow_le_pow_right (by decide) (by simp only [CP.W]; omega_using [])
    have p1 : 1 < 2 ^ (32 * P.W) := Nat.one_lt_two_pow (by have := pre.wge; omega_using [this])
    rw [sub32_val (by omega) p1]
    simp only [show ¬ cv P σ < 1 by omega_using [hodd], ↓reduceIte]
  all_goals simp (config := {decide := true}) only [A3, A0, upd, ↓reduceIte]

end

end VG.Proof.Dsa.Arm.Prime
