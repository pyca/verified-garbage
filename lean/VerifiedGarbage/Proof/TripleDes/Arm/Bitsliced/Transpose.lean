module

public import VerifiedGarbage.Proof.TripleDes.Arm.Bitsliced.Machine
public import VerifiedGarbage.Proof.Framework.Arm.Linear
public import VerifiedGarbage.Proof.TripleDes.Arm.Bitsliced.SboxLit
import VerifiedGarbage.Proof.Framework.Bitslice.Lanes
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Arm.Lit
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Arm.Call
import VerifiedGarbage.Proof.Framework.Arm.Inline
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.TripleDes.Arm.Bitsliced.Machine
meta import VerifiedGarbage.Proof.Framework.Arm.Linear
meta import VerifiedGarbage.Proof.TripleDes.Arm.Bitsliced.SboxLit

/-!
# The transposition of the state on ARMv7, by evaluation

The transposition (`transpose`) only moves and XORs bits of the 64 state
words and masks them with constants it builds in registers: the lane domain
evaluates it on words of atoms (bit `t` of word `i` is atom `32 i + t`), and
the check that bit `p` of word `32 h + j` is then atom `32 (32 h + p) + j`
proves that it transposes each half of any 64 words (`transposeW`).
-/

-- separate module: builds in parallel with `Pass`, which does not import it

@[expose] public section

namespace VG.Proof.TripleDes.Arm.Bitsliced

open VG VG.Arm VG.Arm.Straight VG.Bitslice VG.Impl.TripleDes.Arm.Bitslice

/-- Each half of 64 words of 32 bits, transposed: bit `b` of word `32 h + j`
is bit `j` of word `32 h + b`. -/
def transposeW (W : Nat → BitVec 32) : Nat → BitVec 32 := fun j =>
  ofBits 32 fun b => (W (32 * (j / 32) + b)).getLsbD (j % 32)

def transEnv : Env (Nat × Nat) :=
  { reg := fun _ => none,
    slot := fun k => if spills ≤ k ∧ k < spills + 64 then some (inWord (k - spills)) else none }

def transPost (e : Env (Nat × Nat)) : Bool :=
  (List.range 64).all fun j =>
    e.slot (spills + j) == some (outWord (fun p => [32 * (32 * (j / 32) + p) + j % 32]))

theorem transpose_check :
    check (lanes 32 11) varsCfg (fun _ => none) (instrs transposeProg.lit) transEnv transPost = true := by
  lit_decide

theorem transpose_code : instrs transposeProg.lit = transpose := by
  rw [← transposeProg.lit_eq]; rfl

theorem transpose_ok {s : State} (h : Room s) :
    ∃ s', runBlock isa transpose s = some s' ∧ (∀ j < 64, words s' j = transposeW (words s) j) ∧
      s'.gpr .r3 = s.gpr .r3 ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      Frame [stR s] s.mem s'.mem := by
  have hrel : Rel (LaneRel 11 (assign (words s) (2 ^ 11))) varsCfg (fun _ => none) transEnv s := by
    refine ⟨(fun r a h => by cases h), (fun k a hk hsl => ?_),
      (fun _ _ hk => by simp [varsCfg] at hk), (fun _ _ h => by cases h)⟩
    simp only [transEnv] at hsl
    split at hsl
    · rename_i hk'
      cases hsl
      have hw : s.mem.readW (wordAddr (s.gpr varsCfg.base) k) 32 = words s (k - spills) := by
        rw [words, fw, show spills + (k - spills) = k by omega_using [hk']]; rfl
      rw [hw]
      exact inWord_rel (words s) (by omega_using [hk'])
    · cases hsl
  obtain ⟨e', he, hpost⟩ := of_check _ _ _ transpose_check
  rw [transpose_code] at he
  obtain ⟨s', hs', p⟩ := run lanes_sound (varsCfg_ok h) hrel he
  refine ⟨s', hs', fun j hj => ?_, p.base, p.rd, p.wr, p.sp, p.frame⟩
  have hpj := List.all_eq_true.mp hpost j (List.mem_range.mpr hj)
  have hs := p.rel.slot (spills + j) _ (by simp only [varsCfg]; omega_using [hj]) (beq_iff_eq.mp hpj)
  have bits := outWord_rel (fun q hq a ha => by simp at ha; omega_using [hj, hq, ha]) hs
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have hsj : words s' j = s'.mem.readW (wordAddr (s'.gpr varsCfg.base) (spills + j)) 32 := rfl
  rw [hsj, bits b hb]
  simp only [xorBits_cons, xorBits_nil, Bool.xor_false, transposeW, getLsbD_ofBits, hb,
    decide_true, Bool.true_and]
  exact bitOf_word (words s) (32 * (j / 32) + b) (j % 32) (Nat.mod_lt _ (by decide))

theorem transpose_keeps7 : (instrs transposeProg.lit).all (keepsW 7) = true := by lit_decide

/-- A call of the transposition (`transposeCall`) does what it does
(`transpose_ok`): the function keeps `lr` in word 7 of the working space, which
no instruction of the transposition stores to, so that it returns. -/
theorem transposeCall_ok {s : State} (h : Room s) :
    WP isa transposeCall s fun s' => (∀ j < 64, words s' j = transposeW (words s) j) ∧
      s'.gpr .r3 = s.gpr .r3 ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      Frame [stR s] s.mem s'.mem := by
  let c := s.callEntry
  have g3 : c.gpr .r3 = s.gpr .r3 := State.callEntry_gpr _ (by decide)
  have hc : Room c := h.congr g3 rfl
  let u := stFw c 7 (c.gpr .lr)
  have hu : Room u := hc.stFw _ _
  have e₁ : runBlock isa [.str .lr base transposeLrOff] c = some u := by
    rw [runBlock_cons, show base = .r3 from rfl, exec_strFw hc (off := transposeLrOff) 7 rfl (by decide),
      runStep_some, runBlock_nil]
  have hw : ∀ y < 64, words u y = words s y := fun y hy => by
    rw [words, fw_stFw hc (by decide) (by unfold spills; omega_using [hy]),
      ite_eq_right (by unfold spills; omega_using [])]
    simp only [words, fw, c, State.callEntry_mem, State.callEntry_gpr _ (show Reg.r3 ∉ linkRegs by decide)]
  obtain ⟨v, run, w, r3, rd, wr, sp, f⟩ := transpose_ok hu
  obtain ⟨t, v, he, rfl⟩ := WP.of_runBlock (Q := fun x => x = v) ⟨v, run, rfl⟩
  have l7 : fw v 7 = fw u 7 :=
    exec_keepsWord (k := 7) (c := .block transpose) (by decide) (fun i hi => by
      have hi' : i ∈ instrs transposeProg.lit := by rw [transpose_code]; exact hi
      exact List.all_eq_true.mp transpose_keeps7 i hi') rfl he hu.fit
  have hv : Room v := hu.congr r3 wr
  let x := v.setReg .lr (fw v 7)
  have body : WP isa transposeFn c fun s' => s' = x := by
    refine WP.seq (WP.of_runBlock ⟨u, e₁, WP.seq ⟨t, v, he, WP.of_runBlock ⟨x, ?_, rfl⟩⟩⟩)
    rw [runBlock_cons, show base = .r3 from rfl, exec_ldrFw hv (off := transposeLrOff) 7 rfl (by decide),
      runStep_some, runBlock_nil]
  obtain ⟨t', x', hx, rfl⟩ := body
  have lr : x.gpr .lr = c.gpr .lr := by
    rw [RegUpd.gpr_setReg_self, l7, fw_stFw hc (by decide) (by decide), ite_eq_left rfl]
  refine ⟨_, x, .call (call_callEntry s) hx (by show (if _ then _ else _) = _; rw [ite_eq_left lr]),
    fun j hj => ?_, ?_, rd, wr, sp, ?_⟩
  · simp only [words]
    rw [fw_setReg _ (by decide)]
    refine (w j hj).trans ?_
    refine BitVec.eq_of_getLsbD_eq fun b hb => ?_
    simp only [transposeW, getLsbD_ofBits, hw (32 * (j / 32) + b) (by omega_using [hj, hb])]
  · rw [RegUpd.gpr_setReg_of_ne _ _ (by decide)]; exact r3.trans g3
  · have f₁ : Frame [stR s] s.mem u.mem := by
      have := stFw_frame hc (k := 7) (n := spills + 64) (by decide) (by decide) (c.gpr .lr)
      rwa [show headR c (spills + 64) = stR s from stR_congr g3, State.callEntry_mem] at this
    rw [show stR u = stR s from stR_congr g3] at f
    exact f₁.trans f

end VG.Proof.TripleDes.Arm.Bitsliced
