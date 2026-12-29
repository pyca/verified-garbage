module

public import VerifiedGarbage.Proof.Framework.AArch64.Inline
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Residue
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.AArch64.Reduce

/-!
# Code that stores only at given offsets of a base register (AArch64)

`Exec.storeFrame`: code whose every instruction stores nothing but the eight
bytes at `x3 + d`, for offsets `d` that `ok` accepts (sixteen bytes at
`x3 + d`, for `strq`, if it accepts `d` and `d + 8`), and never writes `x3`
(`storesAt ok`, checked of every instruction by evaluation), keeps `x3` and
every byte that no such store covers (`Unstored`), whatever its loops and
calls.
-/

@[expose] public section

namespace VG.AArch64

/-- Whether `i` stores nothing but the eight bytes at `x3 + d`, for `ok d` (the sixteen bytes at
`x3 + d`, for `ok d` and `ok (d + 8)`), and does not write `x3`. -/
def storesAt (ok : Nat → Bool) : Instr → Bool
  | .str .x _ .x3 d => ok d
  | .strq _ .x3 d => ok d && ok (d + 8)
  | .str .. | .strb .. | .strh .. | .strSp .. | .strbSp .. | .strSp32 .. | .strq .. | .stp .. | .stp32 .. | .stpq .. | .strz .. | .stpz .. | .stur .. | .strR .. | .sturq .. | .stpqPost .. | .strPost .. | .strdR .. | .strdZr .. | .st1 .. | .st1Post .. | .st1PostR .. | .st1x4 .. | .st1x4Post .. | .push _ | .pop _ | .pushPair .. | .popPair .. | .strLrPre _ | .ldrLrPost _ | .sturFp | .ldurFp | .alloc _ | .free _
  | .allocDyn .. | .freeDyn _ | .blr _ => false
  | i => !clobbers i .x3

private theorem storesAt_cases {ok : Nat → Bool} {i : Instr} (h : storesAt ok i = true) :
    (∃ t d, i = .str .x t .x3 d ∧ ok d = true) ∨ (∃ t d, i = .strq t .x3 d ∧ (ok d && ok (d + 8)) = true) ∨
      Residue.isStore i = false := by
  cases i with
  | str sz t n d => cases sz <;> cases n <;> first | exact .inl ⟨t, d, rfl, h⟩ | cases h
  | strq t n d => cases n <;> first | exact .inr (.inl ⟨t, d, rfl, h⟩) | cases h
  | _ => first | exact .inr (.inr rfl) | cases h

private theorem storesAt_clobbers {ok : Nat → Bool} {i : Instr} (h : storesAt ok i = true) : clobbers i .x3 = false := by
  cases i with
  | str | strq => rfl
  | _ => first | cases h; done | exact (Bool.not_eq_true' _).mp h

/-- The byte at `a` is in no store at `base + d`, for `ok d`. -/
def Unstored (ok : Nat → Bool) (base a : Addr) : Prop :=
  ∀ d, ok d = true → ¬ (a - (base + BitVec.ofNat 64 d)).toNat < 8

private theorem exec_mem_of_noStore {i : Instr} {s s' : State} (h : exec i s = some s')
    (hi : Residue.isStore i = false) : s'.mem = s.mem := by
  cases i with
  | str | strb | strh | strq | strz | stp | stp32 | stpq | stpz | strSp | strbSp | strSp32 | stur | strR | sturq | stpqPost
  | strPost | strdR | strdZr | st1 | st1Post | st1PostR | st1x4 | st1x4Post => cases hi
  | ldrdPost t n off => obtain ⟨_, rfl⟩ := exec_ldrdPost_eq h; rfl
  | ld1PostR t n m => obtain ⟨_, rfl⟩ := exec_ld1PostR_eq h; rfl
  | ld1rPost t n => obtain ⟨_, rfl⟩ := exec_ld1rPost_eq h; rfl
  | ld1x4 t n => obtain ⟨_, _, _, _, rfl⟩ := exec_ld1x4_eq h; rfl
  | ld1x4Post t n => obtain ⟨_, _, _, _, rfl⟩ := exec_ld1x4Post_eq h; rfl
  | ldrPost ms t n off => obtain ⟨-, _, rfl⟩ := exec_ldrPost_eq h; rfl
  | ldpqPost t1 t2 n off => obtain ⟨_, _, rfl⟩ := exec_ldpqPost_eq h; rfl
  | ld1Post t n | ldurh t n imm9 | ldurq t n imm9 | ldur ms t n imm9 | ldrR ms t n m sc | ldrshR t n m | ldrdR t n m sc | ld1 t n => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | ldpq t1 t2 n off => obtain ⟨_, _, rfl⟩ := exec_ldpq_eq h; rfl
  | ldp t1 t2 n off => obtain ⟨_, _, rfl⟩ := exec_ldp_eq h; rfl
  | ldp32 t1 t2 n off => obtain ⟨_, _, rfl⟩ := exec_ldp32_eq h; rfl
  | ldpSp t1 t2 off => obtain ⟨_, _, rfl⟩ := exec_ldpSp_eq h; rfl
  | ldpPost t1 t2 n off => obtain ⟨_, _, rfl⟩ := exec_ldpPost_eq h; rfl
  | ldr sz t n off =>
    simp only [reduceExec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, -, v, -, rfl⟩ := h
    rfl
  | ldrb t n off | ldrh t n off | ldrsh t n off =>
    simp only [reduceExec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, -, v, -, rfl⟩ := h
    rfl
  | ldrq t n off | ldrd t n off =>
    simp only [reduceExec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, -, v, -, rfl⟩ := h
    rfl
  | vop op =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, -, rfl⟩ := h
    rfl
  | ldrSp t off | ldrbSp t off | ldrSp32 t off =>
    simp only [reduceExec] at h
    split at h <;> [skip; cases h]
    obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  | ccmp sz n imm nzcv cond | ccmpR sz n m nzcv cond =>
    simp only [reduceExec] at h
    split at h <;> [skip; cases h]
    simp only [Option.some.injEq] at h; subst h
    split <;> rfl
  | push _ | pop _ | pushPair _ _ _ | popPair _ _ _ | strLrPre _ | ldrLrPost _ | sturFp | ldurFp | alloc _ | free _ | allocDyn _ _ _ | freeDyn _
  | blr _ => simp only [reduceExec, reduceCtorEq] at h
  | _ =>
    simp only [reduceExec] at h
    first
    | (simp only [Option.some.injEq] at h; subst h; rfl)
    | (split at h <;> [skip; cases h]
       simp only [Option.some.injEq] at h; subst h; rfl)

open Classical in
/-- What `Exec.storeFrame` keeps: `x3`, and the bytes no store covers. -/
noncomputable def storeGet (ok : Nat → Bool) (s : State) : Addr × (Addr → BitVec 8) :=
  (s.gpr .x3, fun a => if Unstored ok (s.gpr .x3) a then s.mem a else 0)

theorem exec_storeGet {ok : Nat → Bool} {i : Instr} {s s' : State} (hi : storesAt ok i = true)
    (h : exec i s = some s') : storeGet ok s' = storeGet ok s := by
  have h3 : s'.gpr .x3 = s.gpr .x3 := exec_gpr (storesAt_clobbers hi) h
  have hm : ∀ a, Unstored ok (s.gpr .x3) a → s'.mem a = s.mem a := by
    intro a ha
    rcases storesAt_cases hi with ⟨t, d, rfl, hd⟩ | ⟨t, d, rfl, hd⟩ | hi
    · simp only [reduceExec, Option.bind_eq_some_iff, State.store, addr] at h
      obtain ⟨a₀, ha₀, h⟩ := h
      split at ha₀ <;> [skip; cases ha₀]
      simp only [Option.some.injEq] at ha₀; subst ha₀
      split at h <;> cases h
      exact Mem.write_apply (ha d hd)
    · simp only [reduceExec, Option.bind_eq_some_iff, State.store, addr] at h
      obtain ⟨a₀, ha₀, h⟩ := h
      split at ha₀ <;> [skip; cases ha₀]
      simp only [Option.some.injEq] at ha₀; subst ha₀
      split at h <;> cases h
      simp only [Bool.and_eq_true] at hd
      refine Mem.write_apply fun hlt => ?_
      have h1 := ha d hd.1
      have h2 := ha (d + 8) hd.2
      rw [Offset.sub_add_eq] at h1 h2 hlt
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at h1 h2 hlt
      have := (a - s.gpr .x3).isLt
      omega_using [hlt, h1, h2]
    · exact congrFun (exec_mem_of_noStore h hi) a
  unfold storeGet
  rw [h3]
  refine Prod.ext rfl (funext fun a => ?_)
  dsimp only
  by_cases ha : Unstored ok (s.gpr .x3) a
  · simp only [ha, ↓reduceIte, hm a ha]
  · simp only [ha, ↓reduceIte]

/-- **Code that stores only at `x3 + d`, for `ok d`,** and never writes `x3`, keeps `x3` and
every byte that no such store covers. -/
theorem Exec.storeFrame {ok : Nat → Bool} {c : Prog isa} (hc : ∀ i ∈ instrs c, storesAt ok i = true)
    {s s' : State} {t : List Leak} (h : Exec isa c s t s') :
    s'.gpr .x3 = s.gpr .x3 ∧ ∀ a, Unstored ok (s.gpr .x3) a → s'.mem a = s.mem a := by
  have e := Exec.keep (storeGet ok) (ok := fun i => storesAt ok i = true)
    (fun hi he => exec_storeGet hi he) (fun {_ j _ _ _ _} hj _ hq _ => by
      change pop j _ _ = some _ at hq
      cases j <;> simp [storesAt, pop] at hj hq) hc
    (.inr fun s s₁ s₂ s' hcall hr hb => by
      rw [ret_eq hr, hb]
      obtain ⟨-, -, -, hm, hg⟩ := call_eq hcall
      unfold storeGet
      rw [hm, hg _ (by decide)]) h
  have e1 := congrArg Prod.fst e
  simp only [storeGet] at e1
  refine ⟨e1, fun a ha => ?_⟩
  have e2 := congrFun (congrArg Prod.snd e) a
  simp only [storeGet] at e2
  rw [e1] at e2
  simp only [ha, ↓reduceIte] at e2
  exact e2

/-- `Exec.storeFrame` beside any postcondition. -/
theorem WP.storeFrame {ok : Nat → Bool} {c : Prog isa} (hc : ∀ i ∈ instrs c, storesAt ok i = true)
    {s : State} {Q : State → Prop} (h : WP isa c s Q) :
    WP isa c s fun t => Q t ∧ t.gpr .x3 = s.gpr .x3 ∧ ∀ a, Unstored ok (s.gpr .x3) a → t.mem a = s.mem a := by
  obtain ⟨tr, t, he, hq⟩ := h
  exact ⟨tr, t, he, hq, Exec.storeFrame hc he⟩

end VG.AArch64
