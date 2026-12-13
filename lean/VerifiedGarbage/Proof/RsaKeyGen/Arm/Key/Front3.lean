module

public import VerifiedGarbage.Proof.RsaKeyGen.Arm.Key.Loads
public import VerifiedGarbage.Proof.RsaKeyGen.Arm.Key.St
public import VerifiedGarbage.Proof.RsaKeyGen.Arm.Key.Taint0
public import VerifiedGarbage.Proof.RsaKeyGen.Arm.Key.Vals
import VerifiedGarbage.Proof.Bignum.Arm.PrecomputeState
import VerifiedGarbage.Proof.Bignum.Arm.WideMul
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Rsa.Arm.CvLoad
import VerifiedGarbage.Proof.Rsa.Arm.KeyBits
import VerifiedGarbage.Proof.Rsa.Arm.RdTwos
import VerifiedGarbage.Proof.Rsa.Arm.Stage.KS
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Loads
import VerifiedGarbage.Proof.Rsa.Arm.Stage.MM
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Mont
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Numbers
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Stores
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Taint2
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Taint4
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Tools
import VerifiedGarbage.Proof.Rsa.Arm.Stage.VP
import VerifiedGarbage.Proof.Rsa.BoolNat
import VerifiedGarbage.Proof.Rsa.Sub32
import VerifiedGarbage.Proof.Rsa.TwosMath
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Key.Mul
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.RsaKeyGen.Arm.Key.Taint0

/-! # An RSA key on ARMv7: the pieces of `p`, `q` and `lcm(p − 1, q − 1)` the taint analysis checks -/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Key
open VG VG.Arm VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Key

theorem ltPQ_taint : Cert (seqs (ltS sLt aP0 aQ0)) := ⟨_, by taint_decide⟩
theorem selP_taint : Cert (sel aP aP0 aQ0 sLt) := ⟨_, by taint_decide⟩
theorem selQ_taint : Cert (sel aQ aQ0 aP0 sLt) := ⟨_, by taint_decide⟩
theorem ltP1_taint : Cert (seqs (ltS sPz aP aOne)) := ⟨_, by taint_decide⟩
theorem selPm_taint : Cert (sel aPm aTmp aZero sPz) := ⟨_, by taint_decide⟩
theorem ltQ1_taint : Cert (seqs (ltS sQz aQ aOne)) := ⟨_, by taint_decide⟩
theorem selQm_taint : Cert (sel aQm aTmp aZero sQz) := ⟨_, by taint_decide⟩

theorem myQm_taint : Cert (copy aMy aQm) := ⟨_, by taint_decide⟩
theorem mxPm_taint : Cert (copy aMx aPm) := ⟨_, by taint_decide⟩
theorem maZero_taint : Cert (copy aMa aZero) := ⟨_, by taint_decide⟩
theorem fMa_taint : Cert (copy aF aMa) := ⟨_, by taint_decide⟩
theorem uPm_taint : Cert (copy aU aPm) := ⟨_, by taint_decide⟩
theorem vQm_taint : Cert (copy aV aQm) := ⟨_, by taint_decide⟩

/-- The tail of `bothEven`: `sH := ¬(sBu ∨ sBv)`. -/
abbrev norTail : List Instr :=
  [.ldr .r1 .r8 sBu, .ldr .r2 .r8 sBv, .dp .orr .r1 .r1 (.reg .r2), .dp .eor .r1 .r1 (.imm 1), .str .r1 .r8 sH]

theorem bothEven_eq : bothEven = bitOf sBu aU ++ (bitOf sBv aV ++ norTail) := by
  simp only [bothEven, List.append_assoc]

theorem bitU_taint : Cert (.block (bitOf sBu aU)) := ⟨_, by taint_decide⟩
theorem bitV_taint : Cert (.block (bitOf sBv aV)) := ⟨_, by taint_decide⟩
theorem nor_taint : Cert (.block norTail) := ⟨_, by taint_decide⟩
theorem tU_taint : Cert (copy aTmp aU) := ⟨_, by taint_decide⟩
theorem tV_taint : Cert (copy aTmp aV) := ⟨_, by taint_decide⟩
theorem tF_taint : Cert (copy aTmp aF) := ⟨_, by taint_decide⟩
theorem t2U_taint : Cert (copy aTmp2 aU) := ⟨_, by taint_decide⟩
theorem t2V_taint : Cert (copy aTmp2 aV) := ⟨_, by taint_decide⟩
theorem t2F_taint : Cert (copy aTmp2 aF) := ⟨_, by taint_decide⟩
theorem sU_taint : Cert (sel aU aTmp aTmp2 sH) := ⟨_, by taint_decide⟩
theorem sV_taint : Cert (sel aV aTmp aTmp2 sH) := ⟨_, by taint_decide⟩
theorem sF_taint : Cert (sel aF aTmp aTmp2 sH) := ⟨_, by taint_decide⟩

theorem cntDown_taint : Cert (.block cntDown) := ⟨_, by taint_decide⟩
theorem strHc_taint : Cert (.block [.str .r6 .r8 sHc]) := ⟨_, by taint_decide⟩

theorem bitVe_taint : Cert (.block (bitOf sVe aV)) := ⟨_, by taint_decide⟩
theorem notVe_taint : Cert (.block (notS sVe sVe)) := ⟨_, by taint_decide⟩
theorem selU2_taint : Cert (sel aU2 aU aV sVe) := ⟨_, by taint_decide⟩
theorem selV2_taint : Cert (sel aV2 aV aU sVe) := ⟨_, by taint_decide⟩
theorem ltV2_taint : Cert (seqs (ltS sV2 aV2 aTwo)) := ⟨_, by taint_decide⟩
theorem selT2_taint : Cert (sel aTmp2 aV2 aThree sV2) := ⟨_, by taint_decide⟩
theorem mT2_taint : Cert (copy aM aTmp2) := ⟨_, by taint_decide⟩
theorem u2Copy_taint : Cert (copy 0 aU2) := ⟨_, by taint_decide⟩
theorem selG_taint : Cert (sel aG 1 aOne sV2) := ⟨_, by taint_decide⟩
theorem lF_taint : Cert (copy aL aF) := ⟨_, by taint_decide⟩
theorem dvG_taint : Cert (copy aDv aG) := ⟨_, by taint_decide⟩
theorem hdrL_taint : Cert (.block (VG.Impl.Rsa.Arm.Recover.clrW aDv ++
    VG.Impl.Rsa.Arm.CrtValues.divHdr aL aDr aDv aDt)) := ⟨_, by taint_decide⟩

theorem eqE0_taint : Cert (eqS sE0 aE aZero aTmp) := ⟨_, by taint_decide⟩
theorem eqE1_taint : Cert (eqS sE1 aE aOne aTmp) := ⟨_, by taint_decide⟩
theorem bitEo_taint : Cert (.block (bitOf sEo aE)) := ⟨_, by taint_decide⟩
theorem isE0_taint : Cert (.block (isOne sE0)) := ⟨_, by taint_decide⟩
theorem isE1_taint : Cert (.block (isOne sE1)) := ⟨_, by taint_decide⟩
theorem isEo_taint : Cert (.block (isOne sEo)) := ⟨_, by taint_decide⟩

end VG.Proof.RsaKeyGen.Arm.Key

end

/-! # An RSA key on ARMv7: halvings under a mask, words of constants, a flag cleared -/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Key
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Key VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP)
open VG.Proof.Rsa (b2n)

section
variable {P : KP} {E : State → Prop} {A : State → Nat → Nat} {L : List Nat} {V : State → Nat → Nat}
  {LS : List Nat}

/-- `r11 := 0`. -/
theorem St.pmov11 : VP (St P E A L V LS) (.block [.mov .r11 (.imm 0)])
    (fun σ s => St P E A L V LS σ s ∧ s.gpr .r11 = 0) :=
  VP.kv mov11_taint (fun _ _ h => h.2.2) fun σ s ⟨e, h, hw⟩ =>
    wp_mov (op2_imm (by decide)) fun t u => WP.block_nil ⟨⟨e, h.of_rest (u.rest (ws := [.r11]) (by simp)) u.mem,
      hw.of_upd u (by decide) (by decide) (by decide)⟩, u.gpr⟩

/-- `half aTmp2` with `r11 = 0`: `[aTmp2] := [aTmp2] / 2`. -/
theorem St.phalfT2 (h2 : aTmp2 ∈ L) :
    VP (fun σ s => St P E A L V LS σ s ∧ s.gpr .r11 = 0) (half aTmp2)
      (St P E (fun σ => upd (A σ) aTmp2 (A σ aTmp2 / 2)) (aTmp2 :: L) V LS) :=
  VP.kv halfT2_taint (fun _ _ h => h.1.2.2) fun σ s ⟨⟨e, h, hw⟩, r11⟩ =>
    WP.mono (half_ok hw (j := aTmp2) (by decide) (by decide) (by rw [r11]; decide)) fun t ⟨ht, k, v, r⟩ =>
      ⟨e, h.write1 k (by decide) (by simp) r.sp r.rd r.wr (by
        rw [v, r11, h.arrs aTmp2 h2]; simp) (by simp), ht⟩

/-- `halfSel j`: `[j]` halved if the header word `sH` is 1. -/
theorem St.phalfSel {j : Nat} (c1 : Cert (copy aTmp j)) (c2 : Cert (copy aTmp2 j)) (cs : Cert (sel j aTmp aTmp2 sH))
    (hj : j ∈ L) (hjN : j < nArr) (h1 : aTmp ∉ L) (h2 : aTmp2 ∉ L) (hH : sH ∈ LS) (bit : ∀ σ, E σ → V σ sH ≤ 1) :
    VP (St P E A L V LS) (halfSel j)
      (St P E (fun σ => upd (A σ) j (if V σ sH = 0 then A σ j else A σ j / 2)) (j :: L) V LS) := by
  have j1 : j ≠ aTmp := fun x => h1 (x ▸ hj)
  have j2 : j ≠ aTmp2 := fun x => h2 (x ▸ hj)
  simp only [halfSel, seqs]
  refine VP.seq (St.pcopy c1 (by decide) hj (Ne.symm j1)) ?_
  refine VP.seq (St.pcopy c2 (by decide) (List.mem_cons_of_mem _ hj) (Ne.symm j2)) ?_
  refine VP.seq St.pmov11 (VP.seq (St.phalfT2 (by simp)) ?_)
  refine (St.psel cs hjN (by simp) (by simp) j1 j2 hH bit).mono (fun _ _ h => h) fun σ s h =>
    h.mono (fun i hi => ⟨?_, ?_⟩) (fun d hd => ⟨hd, rfl⟩)
  · rcases List.mem_cons.mp hi with rfl | hi
    · simp
    · simp [hi]
  · have v1 : upd (upd (upd (A σ) aTmp (A σ j)) aTmp2 (upd (A σ) aTmp (A σ j) j)) aTmp2
        (upd (upd (A σ) aTmp (A σ j)) aTmp2 (upd (A σ) aTmp (A σ j) j) aTmp2 / 2) aTmp = A σ j := by
      rw [upd_ne _ _ (by decide), upd_ne _ _ (by decide), upd_self]
    have v2 : upd (upd (upd (A σ) aTmp (A σ j)) aTmp2 (upd (A σ) aTmp (A σ j) j)) aTmp2
        (upd (upd (A σ) aTmp (A σ j)) aTmp2 (upd (A σ) aTmp (A σ j) j) aTmp2 / 2) aTmp2 = A σ j / 2 := by
      rw [upd_self, upd_self, upd_ne _ _ j1]
    rw [v1, v2]
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [upd_self, upd_self]
    · have i0 : i ≠ aTmp := fun x => h1 (x ▸ hi)
      have i2 : i ≠ aTmp2 := fun x => h2 (x ▸ hi)
      by_cases ij : i = j
      · subst ij; rw [upd_self, upd_self]
      · rw [upd_ne _ _ ij, upd_ne _ _ ij, upd_ne _ _ i2, upd_ne _ _ i2, upd_ne _ _ i0]

/-- `setWd j o x`: word `o / 4` of `[j]` := `x`, above the number. -/
theorem St.psetWd {j o x : Nat} (cert : Cert (.block (setWd j o x))) (hj : j ∈ L) (ho : o % 4 = 0)
    (how : o / 4 < 20) (hx : encodable (BitVec.ofNat 32 x) = true)
    (hl : ∀ σ, E σ → A σ j < 2 ^ (32 * (o / 4))) :
    VP (St P E A L V LS) (.block (setWd j o x))
      (St P E (fun σ => upd (A σ) j (A σ j + 2 ^ (32 * (o / 4)) * (x % 2 ^ 32))) (j :: L) V LS) :=
  VP.kv cert (fun _ _ h => h.2.2) fun σ s ⟨e, h, hw⟩ => by
    rw [← List.append_nil (setWd j o x)]
    have hj' := h.live_lt j hj
    refine setWd_ok hw hj' (by decide) ho (by have := h.pre.wge; omega_using [how, this]) hx (by rw [h.arrs j hj]; exact hl σ e)
      fun t ht k v r => WP.block_nil ⟨e, h.write1 k hj' (by simp) r.sp r.rd r.wr (by rw [v, h.arrs j hj]) (by simp),
        ht⟩

/-- `setHi j sh c x`: word `i` of `[j]` := `x`, above the number, for `W 2^sh = 4 i + c`. -/
theorem St.psetHi {j sh c x : Nat} {i : KP → Nat} (cert : Cert (.block (setHi j sh c x))) (hj : j ∈ L)
    (hsh : 1 ≤ sh ∧ sh ≤ 2) (hc : encodable (BitVec.ofNat 32 c) = true) (hx : encodable (BitVec.ofNat 32 x) = true)
    (hi : ∀ σ, E σ → In P σ → P.W * 2 ^ sh = 4 * i P + c ∧ i P < P.W)
    (hl : ∀ σ, E σ → In P σ → A σ j < 2 ^ (32 * i P)) :
    VP (St P E A L V LS) (.block (setHi j sh c x))
      (St P E (fun σ => upd (A σ) j (A σ j + 2 ^ (32 * i P) * (x % 2 ^ 32))) (j :: L) V LS) :=
  VP.kv cert (fun _ _ h => h.2.2) fun σ s ⟨e, h, hw⟩ => by
    rw [← List.append_nil (setHi j sh c x)]
    have hj' := h.live_lt j hj
    obtain ⟨i1, i2⟩ := hi σ e h.pre
    refine setHi_ok hw hj' (by decide) hsh hc hx i1 i2 (by rw [h.arrs j hj]; exact hl σ e h.pre)
      fun t ht k v r => WP.block_nil ⟨e, h.write1 k hj' (by simp) r.sp r.rd r.wr (by rw [v, h.arrs j hj]) (by simp),
        ht⟩

/-- `dZero`: the flag `sOk := 0`. -/
theorem St.pdZero : VP (St P E A L V LS) (.block dZero)
    (St P E A L (fun σ => upd (V σ) sOk (b2n false)) (sOk :: LS)) :=
  VP.kv dZero_taint (fun _ _ h => h.2.2) fun σ s ⟨e, h, hw⟩ => by
    unfold dZero
    refine wp_mov (op2_imm (by decide)) fun s1 u1 => ?_
    have h1 := h.of_rest (u1.rest (ws := [.r1]) (by simp)) u1.mem
    have hw1 := hw.of_upd u1 (by decide) (by decide) (by decide)
    refine h1.str hw1 (by decide) fun t ht hwt _ => WP.block_nil ⟨e, ?_, hwt⟩
    rwa [u1.gpr] at ht

end

end VG.Proof.RsaKeyGen.Arm.Key

end

/-! # An RSA key on ARMv7: the loads and the constants (`loads_vp`)

From the start of the body (`Bk`): every array zeroed, `p`, `q` and `e`
read, and the constants 1, 2, 3, `2^(32 W − 1)`, `2^(16 p_len − 1)` and
`2^33` set: the stage `S0`.
-/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Key
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Key VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP)

/-- The arrays after the loads. -/
def Aload (P : KP) (σ : State) : Nat → Nat := upd (upd (upd (fun _ => 0) aP0 (P0 P σ)) aQ0 (Q0 P σ)) aE P.e

/-- The arrays after the constants. -/
def A0 (P : KP) (σ : State) : Nat → Nat :=
  upd (upd (upd (upd (upd (upd (Aload P σ) aOne 1) aTwo 2) aThree 3) aMod (2 ^ (32 * P.W - 1)))
    aTop (2 ^ (16 * P.K - 1))) aC33 (2 ^ 33)

/-- The arrays the first stage knows. -/
abbrev L0 : List Nat := [aC33, aTop, aMod, aThree, aTwo, aOne, aZero, aD, aE, aQ0, aP0]

/-- The first stage, after the loads and the constants. -/
abbrev S0 (P : KP) (E : State → Prop) : State → State → Prop := St P E (A0 P) L0 (fun _ _ => 0) []

section
variable {P : KP}

theorem setupK_vp {E : State → Prop} :
    VP (fun σ s => E σ ∧ Bk P σ s) (.block setupK) (fun σ s => E σ ∧ Bk P σ s ∧ Ws s P.B P.Z P.W nArr ∧
      slot s.mem P.B 16 = P.W ∧ s.gpr .r0 = P.B + BitVec.ofNat 32 hdr ∧
      s.gpr .lr = BitVec.ofNat 32 (nArr * (P.W + 2)) ∧ s.gpr .r3 = 0) := by
  rw [setupK_eq]
  refine VP.block_append (G := fun σ s => (E σ ∧ Bk P σ s) ∧ s.gpr .r8 = P.B) ?_
    (VP.block_append (G := fun σ s => ((E σ ∧ Bk P σ s) ∧ s.gpr .r8 = P.B) ∧ s.gpr .r9 = BitVec.ofNat 32 P.K)
      ?_ ?_)
  · show VP _ (.block ([(Reg.r8, aoS)].map fun p => Instr.ldrSp p.1 p.2)) _
    refine VP.ldrSp (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) fun σ s ⟨e, h⟩ => ?_
    · rw [h₁.2.sp, h₁.2.pre.sp, h₂.2.sp, h₂.2.pre.sp]
    · exact h.ldrSp (o := aoS) (by decide) (by decide) fun t u => WP.block_nil
        ⟨⟨e, h.of_rest (u.rest (ws := [.r8]) (by simp)) u.mem⟩, u.gpr.trans h.pre.aS⟩
  · show VP _ (.block ([(Reg.r9, aoPl)].map fun p => Instr.ldrSp p.1 p.2)) _
    refine VP.ldrSp (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) fun σ s ⟨⟨e, h⟩, r8⟩ => ?_
    · rw [h₁.1.2.sp, h₁.1.2.pre.sp, h₂.1.2.sp, h₂.1.2.pre.sp]
    · exact h.ldrSp (o := aoPl) (by decide) (by decide) fun t u => WP.block_nil
        ⟨⟨⟨e, h.of_rest (u.rest (ws := [.r9]) (by simp)) u.mem⟩, by rw [u.other _ (by decide), r8]⟩,
          u.gpr.trans h.pre.aPl⟩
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
  refine VP.taint [.r0, .lr] zero_taint (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_)
    fun σ s ⟨e, h, hw, cnt, p0, plr, r3⟩ => WP.mono (zero_ls h hw cnt p0 plr r3) fun t ht => ⟨e, ht⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl)
  · rw [h₁.2.2.2.2.1, h₂.2.2.2.2.1]
  · rw [h₁.2.2.2.2.2.1, h₂.2.2.2.2.2.1]

/-- `loadArg o j`: array `j` := the number whose pointer and length are the
frame words `o` and `o + 4`. -/
theorem loadArg_vp {o j : Nat} {E : State → Prop} {A : State → Nat → Nat} {src : BitVec 32} {k : Nat}
    (cert : LCert j) (hj : j < nArr) (ho' : o + 8 ≤ 112) (ho4 : o % 4 = 0)
    (hin : ∀ σ, In P σ → fw σ.mem P o = src ∧ fw σ.mem P (o + 4) = BitVec.ofNat 32 k ∧
      InRegions (σ.rd ++ σ.wr) (State.addr src) k ∧ Region.Disjoint ⟨State.addr src, k⟩ P.rS ∧
      src.toNat + k ≤ 2 ^ 32 ∧ 0 < k ∧ k ≤ P.K) :
    VP (fun σ s => E σ ∧ LS P σ (A σ) s) (seqs (loadArg o j)) (fun σ s => E σ ∧
      LS P σ (upd (A σ) j (Spec.Rsa.os2ip (Spec.Rsa.bytesAt σ.mem (State.addr src) k))) s) := by
  simp only [loadArg, seqs]
  refine VP.seq (G := fun σ s => (E σ ∧ LS P σ (A σ) s) ∧ s.gpr .r4 = src ∧ s.gpr .r6 = BitVec.ofNat 32 k) ?_ ?_
  · show VP _ (.block ([(Reg.r4, o), (Reg.r6, o + 4)].map fun p => Instr.ldrSp p.1 p.2)) _
    refine VP.ldrSp (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) fun σ s ⟨e, h⟩ => ?_
    · rw [h₁.2.bk.sp, h₁.2.bk.pre.sp, h₂.2.bk.sp, h₂.2.bk.pre.sp]
    · obtain ⟨e1, e2, -⟩ := hin σ h.bk.pre
      refine h.bk.ldrSp (o := o) (by omega_using [ho']) ho4 fun s1 u1 => ?_
      have r1 := u1.rest (ws := [.r4]) (by simp)
      have b1 := h.bk.of_rest r1 u1.mem
      refine b1.ldrSp (o := o + 4) (by omega_using [ho']) (by omega_using [ho4]) fun t u2 => WP.block_nil ?_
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
    · obtain ⟨-, -, rd, sS, fit, hk, hkK⟩ := hin σ h.bk.pre
      refine WP.mono (load_okK h.bk h.ws hj rd sS fit hk hkK p4 p6) fun t ⟨bt, wt, k, v, r⟩ => ⟨e, bt, wt, ?_, ?_⟩
      · rw [k.slot (e := 16) (by decide) (by simp)]; exact h.cnt
      · intro i hi
        by_cases e' : i = j
        · subst e'; rw [upd_self, v]
        · rw [upd_ne _ _ e', ← h.full i hi]
          refine k.full (fun x hx ex => e' (by simp at hx; rw [← ex, hx])) (by simp) (h.bk.pre.fit hi)

/-- The stage of the loads, as a stage of the body. -/
theorem LS.st {E : State → Prop} {σ s : State} {A : State → Nat → Nat} {L : List Nat} (h : LS P σ (A σ) s)
    (e : E σ) (hl : ∀ j ∈ L, j < nArr ∧ A σ j < 2 ^ (32 * P.W)) : St P E A L (fun _ _ => 0) [] σ s := by
  refine ⟨e, ⟨h.bk.pre, h.bk.sp, h.bk.rd, h.bk.wr, h.bk.frame, h.cnt, fun j hj => ?_, fun _ h => absurd h List.not_mem_nil,
    fun j hj => (hl j hj).1, fun _ h => absurd h List.not_mem_nil⟩, h.ws⟩
  have f := h.full j (hl j hj).1
  have lt := (hl j hj).2
  rw [← f] at lt ⊢
  exact VG.Proof.Rsa.Arm.CrtValues.val32_low2 lt

theorem pow_mod_top (a : Nat) : 2 ^ a * ((0x80000000 : Nat) % 2 ^ 32) = 2 ^ (a + 31) := by
  exact (Nat.pow_add 2 a 31).symm

/-- The constants. -/
theorem consts_vp {E : State → Prop} :
    VP (fun σ s => E σ ∧ LS P σ (Aload P σ) s) (.block consts) (S0 P E) := by
  have st : VP (St P E (Aload P) L0 (fun _ _ => 0) []) (.block consts) (S0 P E) := by
    show VP _ (.block (setWd aOne 0 1 ++ (setWd aTwo 0 2 ++ (setWd aThree 0 3 ++ (setHi aMod 2 4 0x80000000 ++
      (setHi aTop 2 20 0x80000000 ++ setWd aC33 4 2)))))) _
    have z : ∀ σ j, j ∈ [aOne, aTwo, aThree, aMod, aTop, aC33] → Aload P σ j = 0 := by
      intro σ j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp (config := {decide := true}) only [Aload, upd, ↓reduceIte]
    refine VP.block_append (l₁ := setWd aOne 0 1) (St.psetWd one_taint (by simp) (by decide) (by decide)
      (by decide) fun σ _ => by rw [z σ aOne (by simp)]; exact Nat.two_pow_pos _) ?_
    refine VP.block_append (l₁ := setWd aTwo 0 2) (St.psetWd two_taint (by simp) (by decide) (by decide)
      (by decide) fun σ _ => by simp (config := {decide := true}) only [Aload, upd, ↓reduceIte] <;> exact Nat.two_pow_pos _) ?_
    refine VP.block_append (l₁ := setWd aThree 0 3) (St.psetWd three_taint (by simp) (by decide) (by decide)
      (by decide) fun σ _ => by simp (config := {decide := true}) only [Aload, upd, ↓reduceIte] <;> exact Nat.two_pow_pos _) ?_
    refine VP.block_append (l₁ := setHi aMod 2 4 0x80000000) (St.psetHi (i := fun P => P.W - 1) mod_taint (by simp)
      (by decide) (by decide) (by decide) (fun σ _ pre => by have := pre.wge; omega_using [this])
      fun σ _ _ => by simp (config := {decide := true}) only [Aload, upd, ↓reduceIte] <;> exact Nat.two_pow_pos _) ?_
    refine VP.block_append (l₁ := setHi aTop 2 20 0x80000000) (St.psetHi (i := fun P => P.W - 5) top_taint (by simp)
      (by decide) (by decide) (by decide) (fun σ _ pre => by have := pre.wge; omega_using [this])
      fun σ _ _ => by simp (config := {decide := true}) only [Aload, upd, ↓reduceIte] <;> exact Nat.two_pow_pos _) ?_
    refine (St.psetWd c33_taint (by simp) (by decide) (by decide) (by decide)
      fun σ _ => by simp (config := {decide := true}) only [Aload, upd, ↓reduceIte] <;> exact Nat.two_pow_pos _).mono
      (fun _ _ h => h) fun σ s h => h.mono (fun j hj => ⟨by mem_sub, ?_⟩)
        (fun d hd => ⟨hd, rfl⟩)
    have k1 := h.2.1.pre.k1
    have k8 := h.2.1.pre.k8
    have wge := h.2.1.pre.wge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) only [A0, Aload, upd, ↓reduceIte, Nat.zero_add, pow_mod_top]
    all_goals (refine congrArg (2 ^ ·) ?_; simp only [KP.W] at *; omega_arith)
  refine st.mono (fun σ s ⟨e, h⟩ => h.st e fun j hj => ⟨?_, ?_⟩) (fun _ _ h => h)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have pre := h.bk.pre
    have p8 : 2 ^ (8 * P.K) ≤ 2 ^ (32 * P.W) := Nat.pow_le_pow_right (by decide) (by simp only [KP.W]; omega_using [])
    have p64 : 2 ^ 64 ≤ 2 ^ (32 * P.W) := Nat.pow_le_pow_right (by decide) (by have := pre.wge; omega_using [this])
    have := P0_lt P σ; have := Q0_lt P σ; have := pre.e_lt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) only [Aload, upd, ↓reduceIte] <;> first | exact Nat.two_pow_pos _ | omega_arith

/-- The loads and the constants. -/
theorem loads_vp {E : State → Prop} : VP (fun σ s => E σ ∧ Bk P σ s) loads (S0 P E) := by
  have eL : loads = .seq (.block setupK) (.seq VG.Impl.Bignum.Arm.zero
      (.seq (.block [.ldrSp .r4 aoP, .ldrSp .r6 (aoP + 4)]) (.seq (VG.Impl.Rsa.Arm.CrtValues.load aP0)
      (.seq (.block [.ldrSp .r4 aoQ, .ldrSp .r6 (aoQ + 4)]) (.seq (VG.Impl.Rsa.Arm.CrtValues.load aQ0)
      (.seq (.block [.ldrSp .r4 aoE, .ldrSp .r6 (aoE + 4)]) (.seq (VG.Impl.Rsa.Arm.CrtValues.load aE)
        (.block consts)))))))) := rfl
  rw [eL]
  refine setupK_vp.seq (zero_vp.seq (VP.assoc ?_))
  refine (loadArg_vp (o := aoP) (A := fun _ _ => 0) (src := P.pP) (k := P.K) loadP_taint (by decide) (by decide)
    (by decide) fun σ h => ⟨h.aP, h.aPl, ⟨P.rP, List.mem_append_right _ (by rw [h.wr]; simp), Region.contains_self _ _⟩,
      h.sP.symm, h.fP, by have := h.k1; omega_using [this], Nat.le_refl _⟩).seq (VP.assoc ?_)
  refine (loadArg_vp (o := aoQ) (src := P.qP) (k := P.K) loadQ_taint (by decide) (by decide)
    (by decide) fun σ h => ⟨h.aQ, h.aQl, ⟨P.rQ, List.mem_append_right _ (by rw [h.wr]; simp), Region.contains_self _ _⟩,
      h.sQ.symm, h.fQ, by have := h.k1; omega_using [this], Nat.le_refl _⟩).seq (VP.assoc ?_)
  refine (loadArg_vp (o := aoE) (src := P.eP) (k := P.el) loadE_taint (by decide) (by decide)
    (by decide) fun σ h => ⟨h.aE, h.aEl, h.rdE, h.sE.symm, h.fE, h.el1, by have := h.el2; have := h.k1; omega_arith⟩).seq
    (consts_vp.mono (fun σ s ⟨e, h⟩ => ⟨e, ⟨h.bk, h.ws, h.cnt, fun j hj => ?_⟩⟩) fun _ _ h => h)
  rw [h.full j hj]
  simp only [Aload, h.bk.pre.eB]

end

end VG.Proof.RsaKeyGen.Arm.Key

end

/-! # An RSA key on ARMv7: `p ≥ q`, `p − 1` and `q − 1` (`primes_vp`) -/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Key
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Key VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP sub32)
open VG.Proof.Rsa (b2n)

theorem ite_b2n {α : Type} (p : Prop) [Decidable p] (a b : α) :
    (if b2n (decide p) = 0 then a else b) = if p then b else a := by
  by_cases h : p <;> simp [h, b2n]

theorem b2n_le' (x : Bool) : b2n x ≤ 1 := by cases x <;> decide

/-- The arrays after the primes. -/
def A1 (P : KP) (σ : State) : Nat → Nat :=
  upd (upd (upd (upd (A0 P σ) aP (pv P σ)) aQ (qv P σ)) aPm (pm P σ)) aQm (qm P σ)

abbrev L1 : List Nat := aQm :: aPm :: aQ :: aP :: L0

abbrev S1 (P : KP) (E : State → Prop) : State → State → Prop := St P E (A1 P) L1 (fun _ _ => 0) []

section
variable {P : KP}

theorem sub32_one' {W x : Nat} (hx : x < 2 ^ (32 * W)) :
    (if x < 1 then 0 else sub32 W x 1) = x - 1 := by
  split
  · omega_arith
  · exact sub32_le (by omega_arith) hx

theorem primes_vp {E : State → Prop} : VP (S0 P E) primes (S1 P E) := by
  simp only [primes, List.cons_append, List.nil_append, List.append_assoc]
  refine VP.assoc (VP.seq (St.pltS ltPQ_taint (by simp) (by simp) (by decide) (by decide) (by decide)) ?_)
  refine VP.seq (St.psel selP_taint (by decide) (by simp) (by simp) (by decide) (by decide) (by simp)
    fun _ _ => by simp only [upd_self]; exact b2n_le' _) ?_
  refine VP.seq (St.psel selQ_taint (by decide) (by simp) (by simp) (by decide) (by decide) (by simp)
    fun _ _ => by simp only [upd_self]; exact b2n_le' _) ?_
  refine VP.assoc (VP.seq (St.pltS ltP1_taint (by simp) (by simp) (by decide) (by decide) (by decide)) ?_)
  refine VP.seq (St.psel selPm_taint (by decide) (by simp) (by simp) (by decide) (by decide) (by simp)
    fun _ _ => by simp only [upd_self]; exact b2n_le' _) ?_
  refine VP.assoc (VP.seq (St.pltS ltQ1_taint (by simp) (by simp) (by decide) (by decide) (by decide)) ?_)
  refine (St.psel selQm_taint (by decide) (by simp) (by simp) (by decide) (by decide) (by simp)
    fun _ _ => by simp only [upd_self]; exact b2n_le' _).mono (fun _ _ h => h) fun σ s h =>
      h.mono (fun j hj => ⟨by mem_sub, ?_⟩) (fun d _ => absurd ‹d ∈ []› (by simp))
  have pv' := pv_lt P σ; have qv' := qv_lt P σ
  have p8 : 2 ^ (8 * P.K) ≤ 2 ^ (32 * P.W) := Nat.pow_le_pow_right (by decide) (by simp only [KP.W]; omega_using [])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [A1, A0, Aload, upd, ↓reduceIte, ite_b2n]
  · exact sub32_one' (show qv P σ < _ by omega_using [qv', p8])
  · exact sub32_one' (show pv P σ < _ by omega_using [pv', p8])
  · rfl
  · rfl

end

end VG.Proof.RsaKeyGen.Arm.Key

end

/-! # An RSA key on ARMv7: `φ` and its halving (`halving_vp`)

`φ = pm qm`, then `8 p_len` steps of the halving of `(u, v, φ)` from
`(pm, qm, φ)` while `u` and `v` are both even: the stage `S2`, with the
halving's result `hv` (`Proof/RsaKeyGen/KeyMath.lean`'s `halveIter`).
-/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Key
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Key VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Arm.Recover (VP sub32 VP.of_imp)
open VG.Proof.Rsa (b2n)
open VG.Proof.RsaKeyGen (halveIter halveStep)

section
variable {P : KP} {E : State → Prop} {A : State → Nat → Nat} {L : List Nat} {V : State → Nat → Nat}
  {LS : List Nat}

/-- `norTail`: `sH := ¬(sBu ∨ sBv)`. -/
theorem St.pnor {X Y : State → Bool} (ha : sBu ∈ LS) (hb : sBv ∈ LS) (hX : ∀ σ, E σ → V σ sBu = b2n (X σ))
    (hY : ∀ σ, E σ → V σ sBv = b2n (Y σ)) :
    VP (St P E A L V LS) (.block norTail) (St P E A L (fun σ => upd (V σ) sH (b2n (!(X σ || Y σ)))) (sH :: LS)) :=
  VP.kv nor_taint (fun _ _ h => h.2.2) fun σ s ⟨e, h, hw⟩ => by
    unfold norTail
    refine h.ldr hw ha (r := .r1) (by decide) fun s1 h1 hw1 u1 => ?_
    refine h1.ldr hw1 hb (r := .r2) (by decide) fun s2 h2 hw2 u2 => ?_
    refine wp_dp (op2_reg _ _) fun s3 u3 => ?_
    have h3 := h2.of_rest (u3.rest (ws := [.r1]) (by simp)) u3.mem
    have hw3 := hw2.of_upd u3 (by decide) (by decide) (by decide)
    refine wp_dp (op2_imm (by decide)) fun s4 u4 => ?_
    have h4 := h3.of_rest (u4.rest (ws := [.r1]) (by simp)) u4.mem
    have hw4 := hw3.of_upd u4 (by decide) (by decide) (by decide)
    refine h4.str hw4 (by decide) fun t ht hwt _ => WP.block_nil ⟨e, ?_, hwt⟩
    have x3 : s3.gpr .r1 = BitVec.ofNat 32 (b2n (X σ || Y σ)) := by
      rw [u3.gpr, dpVal, u2.gpr, u2.other _ (by decide), u1.gpr, hX σ e, hY σ e]
      apply BitVec.eq_of_toNat_eq; rw [b2n_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b2n_lt _)]
    rwa [u4.gpr, dpVal, x3, b2n_xor] at ht

/-- `str r6, [r8, #sHc]`. -/
theorem St.pstrHc {n : Nat} :
    VP (fun σ s => St P E A L V LS σ s ∧ s.gpr .r6 = BitVec.ofNat 32 n) (.block [.str .r6 .r8 sHc])
      (St P E A L (fun σ => upd (V σ) sHc (n % 2 ^ 32)) (sHc :: LS)) :=
  VP.kv strHc_taint (fun _ _ h => h.1.2.2) fun σ s ⟨⟨e, h, hw⟩, r6⟩ =>
    h.str hw (by decide) fun t ht hwt _ => WP.block_nil ⟨e, by rwa [r6, BitVec.toNat_ofNat] at ht, hwt⟩

/-- `cntDown`: the count decremented, Z when it reaches 0. -/
theorem St.pcntDown {n : Nat} (hc : sHc ∈ LS) (hn : n + 1 < 2 ^ 32) (hv : ∀ σ, E σ → V σ sHc = n + 1) :
    VP (St P E A L V LS) (.block cntDown)
      (fun σ s => St P E A L (fun σ => upd (V σ) sHc n) (sHc :: LS) σ s ∧ s.z = decide (n = 0)) :=
  VP.kv cntDown_taint (fun _ _ h => h.2.2) fun σ s ⟨e, h, hw⟩ => by
    unfold cntDown
    refine h.ldr hw hc (r := .r1) (by decide) fun s1 h1 hw1 u1 => ?_
    refine wp_subs (op2_imm (by decide)) fun s2 u2 z2 => ?_
    have h2 := h1.of_rest (u2.rest (ws := [.r1]) (by simp)) u2.mem
    have hw2 := hw1.of_upd u2 (by decide) (by decide) (by decide)
    have e2 : s2.gpr .r1 = BitVec.ofNat 32 n := by
      rw [u2.gpr, u1.gpr, hv σ e]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (1 : BitVec 32).toNat = 1 from rfl]
      omega_using []
    refine h2.strz hw2 (by decide) fun t ht hwt zt => WP.block_nil ⟨⟨e, ?_, hwt⟩, ?_⟩
    · rwa [e2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hn])] at ht
    · rw [zt, z2, u1.gpr, hv σ e, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
        BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega_using [])]
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega_using [hn])]
      simp

end

/-- `k` steps of the halving. -/
def hk (P : KP) (σ : State) (k : Nat) : Nat × Nat × Nat := halveIter k (pm P σ, qm P σ, pm P σ * qm P σ)

/-- The arrays after `k` steps of the halving. -/
def AH (P : KP) (σ : State) (k : Nat) : Nat → Nat :=
  upd (upd (upd (A1 P σ) aU (hk P σ k).1) aV (hk P σ k).2.1) aF (hk P σ k).2.2

abbrev LH : List Nat := aF :: aV :: aU :: L1

/-- The halving with `c` steps left. -/
def IH (P : KP) (E : State → Prop) (c : Nat) (σ s : State) : Prop :=
  St P E (fun σ => AH P σ (8 * P.K - c)) LH (fun _ => upd (fun _ => 0) sHc c) [sHc] σ s ∧ c ≤ 8 * P.K

/-- After the halving. -/
abbrev S2 (P : KP) (E : State → Prop) : State → State → Prop :=
  St P E (fun σ => AH P σ (8 * P.K)) LH (fun _ _ => 0) []

section
variable {P : KP}

theorem hk_succ (P : KP) (σ : State) (k : Nat) : hk P σ (k + 1) = halveStep (hk P σ k) :=
  VG.Proof.RsaKeyGen.halveIter_succ' k _

/-- `φ` and the halving's start. -/
theorem halvingStart_vp {E : State → Prop} {c : Prog isa} {G : State → State → Prop}
    (hc : VP (IH P E (8 * P.K)) c G) :
    VP (S1 P E) (seqs [mulFrom aF aPm aQm aZero cnt8, copy aU aPm, copy aV aQm,
      .seq (.block (cnt8 ++ ([.str .r6 .r8 sHc] : List Instr))) c]) G := by
  simp only [seqs]
  have m1 : ∀ σ : State, A1 P σ aMod = 2 ^ (32 * P.W - 1) := fun σ => by
    simp (config := {decide := true}) only [A1, A0, upd, ↓reduceIte]
  have z1 : ∀ σ : State, A1 P σ aZero = 0 := fun σ => by
    simp (config := {decide := true}) only [A1, A0, Aload, upd, ↓reduceIte]
  have pm1 : ∀ σ : State, A1 P σ aPm = pm P σ := fun σ => by
    simp (config := {decide := true}) only [A1, upd, ↓reduceIte]
  have qm1 : ∀ σ : State, A1 P σ aQm = qm P σ := fun σ => by
    simp (config := {decide := true}) only [A1, upd, ↓reduceIte]
  have b8 : ∀ σ : State, pm P σ < 2 ^ (32 * P.W - 1) := fun σ =>
    Nat.lt_of_lt_of_le (pm_lt P σ) (Nat.pow_le_pow_right (by decide) (by simp only [KP.W]; omega_using []))
  refine VP.seq (St.pmulFrom myQm_taint mxPm_taint maZero_taint fMa_taint St.pcnt8 (n := 8 * P.K)
    (fun σ pre => by have := pre.k1; have := pre.k2; omega_arith)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide) (by simp)
    fun σ _ => ⟨z1 σ, by rw [z1, m1]; exact Nat.two_pow_pos _, by rw [pm1, m1]; exact b8 σ, by
      rw [m1, Nat.mul_comm, ← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by simp only [KP.W]; omega_using [])⟩) ?_
  refine VP.seq (St.pcopy uPm_taint (by decide) (by simp) (by decide)) ?_
  refine VP.seq (St.pcopy vQm_taint (by decide) (by simp) (by decide)) ?_
  refine VP.seq ?_ hc
  refine (VP.block_append (l₁ := cnt8) St.pcnt8 St.pstrHc).mono (fun _ _ h => h) fun σ s h =>
    ⟨h.mono (fun j hj => ⟨by mem_sub, ?_⟩) (fun d hd => ⟨hd, ?_⟩), Nat.le_refl _⟩
  · have phi : (0 + qm P σ % 2 ^ (8 * P.K) * pm P σ) % 2 ^ (32 * P.W - 1) = pm P σ * qm P σ := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt (qm_lt P σ), Nat.mul_comm]
      refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (phi_lt P σ) (Nat.pow_le_pow_right (by decide) ?_))
      simp only [KP.W]; omega_using []
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;>
      simp (config := {decide := true}) only [AH, hk, upd, ↓reduceIte, Nat.sub_self, halveIter, pm1, qm1, z1, m1, phi]
  · simp only [List.mem_singleton] at hd; subst hd
    rw [upd_self, upd_self, Nat.mod_eq_of_lt (by have := h.2.1.pre.k2; omega_using [this])]

/-- One step of the halving, with `n + 1` left. -/
theorem halfStep_vp {E : State → Prop} (n : Nat) :
    VP (IH P E (n + 1)) halfStep (fun σ s => isa.eval .ne s = some (decide (0 < n)) ∧
      (n = 0 → IH P E 0 σ s) ∧ (0 < n → IH P E n σ s)) := by
  refine VP.of_imp (p := n + 1 ≤ 8 * P.K ∧ P.K ≤ 512) (fun _ _ h => ⟨h.2, h.1.2.1.pre.k2⟩) fun ⟨hb, k2⟩ => ?_
  refine VP.mono (F := St P E (fun σ => AH P σ (8 * P.K - (n + 1))) LH (fun _ => upd (fun _ => 0) sHc (n + 1)) [sHc])
    ?_ (fun _ _ h => h.1) fun _ _ h => h
  simp only [halfStep, seqs]
  rw [bothEven_eq]
  refine VP.seq (VP.block_append (St.pbitOf bitU_taint (by simp) (by decide))
    (VP.block_append (St.pbitOf bitV_taint (by simp) (by decide))
      (St.pnor (X := fun σ => decide (AH P σ (8 * P.K - (n + 1)) aU % 2 = 1))
        (Y := fun σ => decide (AH P σ (8 * P.K - (n + 1)) aV % 2 = 1)) (by simp) (by simp)
        (fun _ _ => by rw [upd_ne _ _ (by decide), upd_self]) (fun _ _ => by rw [upd_self])))) ?_
  refine VP.seq (St.phalfSel tU_taint t2U_taint sU_taint (by simp) (by decide) (by decide) (by decide) (by simp)
    fun _ _ => by rw [upd_self]; exact b2n_le' _) ?_
  refine VP.seq (St.phalfSel tV_taint t2V_taint sV_taint (by simp) (by decide) (by decide) (by decide) (by simp)
    fun _ _ => by rw [upd_self]; exact b2n_le' _) ?_
  refine VP.seq (St.phalfSel tF_taint t2F_taint sF_taint (by simp) (by decide) (by decide) (by decide) (by simp)
    fun _ _ => by rw [upd_self]; exact b2n_le' _) ?_
  refine (St.pcntDown (n := n) (by simp) (by omega_arith) fun _ _ => by
    simp (config := {decide := true}) only [upd, ↓reduceIte]).mono (fun _ _ h => h) fun σ s ⟨h, z⟩ => ?_
  have st : St P E (fun σ => AH P σ (8 * P.K - n)) LH (fun _ => upd (fun _ => 0) sHc n) [sHc] σ s := by
    refine h.mono (fun j hj => ⟨by mem_sub, ?_⟩) (fun d hd => ⟨by simp only [List.mem_singleton] at hd; simp [hd], ?_⟩)
    · have e : 8 * P.K - n = (8 * P.K - (n + 1)) + 1 := by omega_arith
      rw [e]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;> simp (config := {decide := true}) only [AH, upd, ↓reduceIte]
      all_goals
        rw [hk_succ]
        generalize hk P σ (8 * P.K - (n + 1)) = st
        obtain ⟨u, v, f⟩ := st
        unfold halveStep
        by_cases hu : u % 2 = 0 <;> by_cases hv : v % 2 = 0 <;> simp [hu, hv, b2n]
    · simp only [List.mem_singleton] at hd; subst hd; simp only [upd_self]
  refine ⟨?_, fun h0 => ⟨?_, by omega_using []⟩, fun hp => ⟨st, by omega_arith⟩⟩
  · show some (!s.z) = _; rw [z]; simp only [Option.some.injEq]; by_cases h0 : n = 0 <;> simp [h0] <;> omega_using [h0]
  · subst h0; exact st

/-- `φ` and its halving. -/
theorem halving_vp {E : State → Prop} : VP (S1 P E) halving (S2 P E) := by
  refine VP.of_imp (p := 1 ≤ 8 * P.K) (fun _ _ h => by have := h.2.1.pre.k1; omega_using [this]) fun hk => ?_
  have e : halving = seqs [mulFrom aF aPm aQm aZero cnt8, copy aU aPm, copy aV aQm,
      .seq (.block (cnt8 ++ [.str .r6 .r8 sHc])) (.loop halfStep .ne)] := rfl
  rw [e]
  refine halvingStart_vp ?_
  have l := VP.loop (I := fun c => IH P E c) (fun n => halfStep_vp n) (8 * P.K - 1)
  rw [show 8 * P.K - 1 + 1 = 8 * P.K by omega_using [hk]] at l
  refine l.mono (fun _ _ h => h) fun σ s h => ?_
  exact h.1.mono (fun j hj => ⟨hj, by rw [Nat.sub_zero]⟩) (fun d hd => absurd hd (by simp))

end

end VG.Proof.RsaKeyGen.Arm.Key
