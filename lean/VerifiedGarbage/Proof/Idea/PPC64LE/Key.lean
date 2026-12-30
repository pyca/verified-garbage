module

import VerifiedGarbage.Proof.Idea.KeyBits
public import VerifiedGarbage.Proof.Framework.PPC64LE.Linear
import VerifiedGarbage.Proof.Framework.PPC64LE.Keep
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public import VerifiedGarbage.Impl.Idea.PPC64LE
public import VerifiedGarbage.Spec.Idea.Contract
public import VerifiedGarbage.TCB.PPC64LE.Target
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Idea.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Idea.KeyBits
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Linear
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Keep
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.Impl.Idea.PPC64LE
meta import VerifiedGarbage.Spec.Idea.Contract
meta import VerifiedGarbage.TCB.PPC64LE.Target
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Idea.PPC64LE.Lit
public import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Framework.PPC64LE.Inline

/-!
# IDEA key expansion on PPC64LE

The code (`expandCode`) stores in each schedule doubleword a fixed bit
permutation of the key's two doublewords, checked by evaluation over the lane
domain (`expand_check`, `slots_ok`): bit `p` of doubleword `q` is
the key bit `expandSrc q p`, the one `Spec.Idea.expandKey` takes
(`expandKey_getLsbD`).
-/

@[expose] public section

namespace VG.Proof.Idea.PPC64LE

open VG VG.PPC64LE VG.PPC64LE.StraightK VG.Bitslice VG.Impl.Idea.PPC64LE VG.Impl.Idea

/-- The key's two doublewords at `r3`, the schedule's 13 at `r4`. -/
def eCfg : Cfg := { base := .r4, slots := 13, ext := .r3, exts := 2 }

/-- Bit `p` of doubleword `q`: atom `64 j + t`, bit `t` of key doubleword `j`. -/
def eG (q p : Nat) : List Nat := [64 * (expandSrc q p).1 + (expandSrc q p).2]

/-- Each output slot `j` holds `outWord g`. -/
def slotPost (k : Nat) (souts : List (Nat × (Nat → List Nat))) (e : Env (Nat × Nat)) : Bool :=
  souts.all fun o => outOk k (e.slot o.1) o.2

/-- `linear_ok` with all input words read through `ext` and the output words
in slots. -/
theorem slots_ok {k xb : Nat} {c : Cfg} {is : List Instr} {souts : List (Nat × (Nat → List Nat))}
    (hchk : check (lanes 64 k) c (linExt xb) is (linEnv []) (slotPost k souts) = true)
    {s : State} (hok : Ok c s) (W : Nat → BitVec 64)
    (hext : ∀ j < c.exts,
      64 * (xb + j) + 64 ≤ 2 ^ k ∧ W (xb + j) = s.mem.readW (wordAddr (s.gpr c.ext) j) 64) :
    ∃ s', runBlock isa is s = some s' ∧
      (∀ j g, (j, g) ∈ souts → j < c.slots →
        ∀ p < 64, (s'.mem.readW (wordAddr (s.gpr c.base) j) 64).getLsbD p = xorBits W (g p)) ∧
      Frame [slotRegion c s] s.mem s'.mem := by
  obtain ⟨e', he, hpost⟩ := of_check _ _ _ hchk
  have hrel : Rel (LaneRel k (assign W (2 ^ k))) c (linExt xb) (linEnv []) s := by
    refine ⟨fun r a h => by simp [linEnv] at h, fun j a _ h => by simp [linEnv] at h, fun j a hj h => ?_,
      fun _ _ h => by cases h⟩
    simp only [linExt, Option.some.injEq] at h; subst h
    obtain ⟨h1, h2⟩ := hext j hj
    rw [← h2]; exact inWord_rel W h1
  obtain ⟨s', hs', p⟩ := run lanes_sound hok hrel he
  refine ⟨s', hs', fun j g hjg hj q hq => ?_, p.frame⟩
  obtain ⟨h1, h2⟩ := outOk_spec (List.all_eq_true.mp hpost (j, g) hjg)
  rw [← p.base]
  exact outWord_rel_of_lt h2 (p.rel.slot j _ hj h1) q hq

theorem expand_check : check (lanes 64 7) eCfg (linExt 0) expandCode (linEnv [])
    (slotPost 7 ((List.range 13).map fun q => (q, eG q))) = true := by
  lit_decide

/-- After the code from `s₀`: the schedule holds the subkeys' bits. -/
structure ExpInv (s₀ : State) (t : State) : Prop where
  frame : Frame [⟨s₀.gpr .r4, 104⟩] s₀.mem t.mem
  words : ∀ i < 13, ∀ p < 64, (t.mem.readW (s₀.gpr .r4 + BitVec.ofNat 64 (8 * i)) 64).getLsbD p =
    (Spec.Idea.keyValue (Spec.Idea.keyAt s₀.mem (s₀.gpr .r3))).getLsbD (keyBit (4 * i + p / 16) (p % 16))

/-- What `vg_idea_expand_key` needs of its state: the key (16 bytes at `r3`)
readable, the schedule (104 bytes at `r4`) writable, apart. -/
structure ExpPre (s : State) : Prop where
  key : ⟨s.gpr .r3, 16⟩ ∈ s.rd ++ s.wr
  sched : ⟨s.gpr .r4, 104⟩ ∈ s.wr
  sep : (⟨s.gpr .r3, 16⟩ : Region).Disjoint ⟨s.gpr .r4, 104⟩

theorem code_run (s : State) (hp : ExpPre s) : ∃ t, runBlock isa expandCode s = some t ∧ ExpInv s t := by
  have hok : Ok eCfg s := ⟨fun k hk => ⟨_, hp.sched, by
      have : k < 13 := hk
      exact Offset.contains_base _ (by omega_arith) (by omega_arith)⟩,
    fun k hk => ⟨_, hp.key, by
      have : k < 2 := hk
      exact Offset.contains_base _ (by omega_arith) (by omega_arith)⟩,
    by decide, fun k hk => fun j hj => by
      have h1 : k < 13 := hk
      have h2 : j < 2 := hj
      exact hp.sep.symm.sep (Offset.contains_base _ (by omega_arith) (by omega_arith))
        (Offset.contains_base _ (by omega_arith) (by omega_arith))⟩
  obtain ⟨t, ht, hout, hfr⟩ := slots_ok expand_check hok
    (fun i => s.mem.readW (s.gpr .r3 + BitVec.ofNat 64 (8 * i)) 64)
    (fun j hj => by
      have hj' : j < 2 := hj
      refine ⟨by omega_arith, ?_⟩
      simp only [Nat.zero_add, wordAddr]
      rfl)
  refine ⟨t, ht, hfr, fun i hi p hp64 => ?_⟩
  have src := keyLoc_spec (keyBit_lt (4 * i + p / 16) (p % 16))
  refine (hout i (eG i) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩) hi p hp64).trans ?_
  simp only [eG, xorBits_cons, xorBits_nil, Bool.xor_false]
  rw [bitOf_word _ _ _ (by simpa [expandSrc] using src.2.1),
    readW_getLsbD _ _ (by simpa [expandSrc] using src.2.1), Offset.add_ofNat_add_ofNat]
  simp only [expandSrc] at src ⊢
  rw [src.2.2.1, src.2.2.2, keyValue_getLsbD _ (keyBit_lt _ _), keyAt_getD _ _ (by omega_arith)]

theorem schedule_eq (s₀ t : State) (hi : ExpInv s₀ t) :
    Spec.Idea.scheduleAt t.mem (s₀.gpr .r4) = Spec.Idea.expandKey (Spec.Idea.keyAt s₀.mem (s₀.gpr .r3)) := by
  apply Vector.ext
  intro n hn
  rw [← getD_lt _ 0 hn, ← getD_lt _ 0 hn]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [scheduleAt_getLsbD _ _ hn hb, hi.words (n / 4) (by omega_arith) _ (by omega_arith), expandKey_getLsbD _ hn hb,
    show 4 * (n / 4) + (16 * (n % 4) + b) / 16 = n by omega_arith, show (16 * (n % 4) + b) % 16 = b by omega_arith]

/-- `vg_idea_expand_key` on PPC64LE. -/
def expandContract : Contract isa where
  pre s :=
    let key : Region := ⟨s.gpr .r3, 16⟩
    let sched : Region := ⟨s.gpr .r4, 104⟩
    s.rd = [key] ∧ s.wr = [sched] ∧ key.Disjoint sched
  post s s' := Spec.Idea.scheduleAt s'.mem (s.gpr .r4) =
    Spec.Idea.expandKey (Spec.Idea.keyAt s.mem (s.gpr .r3))
  pub s₁ s₂ := s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.sp = s₂.sp

theorem expand_correct (s : State) (hs : expandContract.pre s) :
    ∃ t s', Exec isa expandKey s t s' ∧ abiPreserved s s' ∧ expandContract.post s s' := by
  obtain ⟨hrd, hwr, hsep⟩ := hs
  obtain ⟨t, ht, hi⟩ := code_run s ⟨by rw [hrd]; simp, by rw [hwr]; simp, hsep⟩
  obtain ⟨tr, s', he, hi, hk⟩ : WP isa expandKey s fun s' => ExpInv s s' ∧ Keep [.r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12] s s' :=
    WP.keep _ (WP.of_runBlock ⟨t, ht, hi⟩) (by lit_decide) (by lit_decide)
  exact ⟨tr, s', he, abiPreserved_of_keep he hk (by decide) (by lit_decide)
    (by rw [← Code.allInstrs_eq]; lit_decide), schedule_eq s s' hi⟩

theorem expand_ct : ConstantTime isa expandContract.pre expandContract.pub expandKey := by
  refine VG.Taint.constantTime (A := taint) (Taint.ofRegs [.r3, .r4]) ?_ (by taint_decide)
  intro s₁ s₂ _ _ h
  refine ⟨h.2.2, fun r hr => ?_⟩
  simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact h.1
  · exact h.2.1

def expandSat : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x2000 | _ => 0
  lr := 0
  sp := 0x4000
  mem _ := 0
  rd := [⟨0x1000, 16⟩]
  wr := [⟨0x2000, 104⟩]

theorem expandKey_verified : Verified target expandKey (Spec.Idea.expandKeyContract abi) :=
  Verified.of_correct expand_correct expand_ct (by
    sig_implies [Spec.Idea.expandKeyContract, Spec.Idea.expandKeySig, Spec.Idea.expandKeyPost, abi,
      argRegs, expandContract] [expandSat] using expandSat)

end VG.Proof.Idea.PPC64LE
