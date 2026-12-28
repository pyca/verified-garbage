module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.Mont
public import VerifiedGarbage.Proof.Mont.X86_64.Row
import VerifiedGarbage.Proof.Weierstrass.X86_64.MontCall
import VerifiedGarbage.Proof.Mont.X86_64.Reloc
public import VerifiedGarbage.Proof.Mont.X86_64.MulP
public import VerifiedGarbage.Proof.Framework.X86_64.CallInline
import VerifiedGarbage.Proof.Mont.X86_64.Sub256
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Inline

/-!
# P-384's sums and differences by calls, on x86-64

`vg_p384_add` and `vg_p384_sub` (`addFn6`, `subFn6`) are the inline code with its
operands read through `rdx = ws + a` and `rcx = ws + b`, and its result written at
`ws + rsi`, for `rsi = o`. A call of one
runs as the inline code, `addR` or `sub384`, does from the state with those registers
so (`addCall6_wp`, `subCall6_wp`), and so meets what the inline code does
(`sumCall6_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Mont

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Impl.Weierstrass.X86_64.Mont
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono)

/-- The registers that hold the operands' offsets, then the addresses of those read. -/
abbrev sumRegs : List Reg := [.rsi, .rdx, .rcx]

/-- The call's arguments: the offsets into `rsi`, `rdx` and `rcx`. -/
theorem sumArgs_ok (s : State) {o a b : Nat} (ho : o < 2 ^ 31) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    WP isa (.block [.mov32 .rsi (.imm (BitVec.ofNat 32 o)), .mov32 .rdx (.imm (BitVec.ofNat 32 a)),
      .mov32 .rcx (.imm (BitVec.ofNat 32 b))]) s fun s' =>
      s'.gpr .rsi = BitVec.ofNat 64 o ∧ s'.gpr .rdx = BitVec.ofNat 64 a ∧ s'.gpr .rcx = BitVec.ofNat 64 b ∧
      Keeps sumRegs s s' := by
  have e : ∀ x : Nat, x < 2 ^ 31 → (BitVec.ofNat 32 x).setWidth 64 = BitVec.ofNat 64 x := fun x h =>
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega_using [h])
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc32, Option.map_some,
    State.setReg32, Option.some.injEq, exists_eq_left', RegUpd.gpr_setReg, reduceCtorEq, ite_true,
    ite_false]
  refine ⟨e o ho, e a ha, e b hb, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  rw [RegUpd.gpr_setReg_of_ne _ _ hr.2.2, RegUpd.gpr_setReg_of_ne _ _ hr.2.1, RegUpd.gpr_setReg_of_ne _ _ hr.1]

/-- `sumPtrs`: the addresses of the operands read. -/
theorem sumPtrs_ok (s : State) :
    WP isa (.block sumPtrs) s fun s' => s'.gpr .rsi = s.gpr .rsi ∧
      s'.gpr .rdx = s.gpr .rdi + s.gpr .rdx ∧ s'.gpr .rcx = s.gpr .rdi + s.gpr .rcx ∧ Keeps sumRegs s s' := by
  apply WP.of_runBlock
  simp only [sumPtrs, runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, Option.bind_some,
    Option.some.injEq, exists_eq_left', RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, reduceCtorEq, ite_true, ite_false]
  refine ⟨trivial, BitVec.add_comm _ _, BitVec.add_comm _ _, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.2.1, hr.2.2, ite_false]

/-- A call of code `I` that reads `[a]` and `[b]` through `rdx` and `rcx` (as `J` does
through `rdi`), then `R` in registers, then the stores at `rsi = o`, runs as the
inline code `J ++ (R ++ stores (low 6) o)`. -/
private theorem sumCall_wp {f : String} {I J R : List Instr} {o a b : Nat}
    (hI : I.all (keepsPtrs sumRegs) = true) (hR : R.all (keepsPtrs [.rsi]) = true)
    (hJ : I.map (Instr.mapMem (unptr [(.rdx, a), (.rcx, b)])) = J)
    (hIo : I.map (Instr.mapMem (unidx [(.rsi, o)])) = I) (hRo : R.map (Instr.mapMem (unidx [(.rsi, o)])) = R)
    (ho : o < 2 ^ 31) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) {s : State} {Q : State → Prop}
    (h : ∀ t, Keeps sumRegs s t → WP isa (.block (J ++ (R ++ stores (low 6) o))) t Q) :
    WP isa (mulCall f (.block (sumPtrs ++ (I ++ (R ++ sumOut6)))) o a b).inline s Q := by
  simp only [mulCall, Code.inline]
  refine WP.seq (WP.mono (sumArgs_ok s ho ha hb) fun s₁ ⟨o₁, a₁, b₁, k₁⟩ => ?_)
  rw [WP.block_append_iff]
  refine WP.mono (sumPtrs_ok s₁) fun t ⟨o₂, a₂, b₂, k₂⟩ => ?_
  rw [o₁] at o₂
  rw [a₁, ← k₂.1 .rdi (by decide)] at a₂
  rw [b₁, ← k₂.1 .rdi (by decide)] at b₂
  have h' := h t (k₁.trans k₂)
  have hO : sumOut6.map (Instr.mapMem (unidx [(.rsi, o)])) = stores (low 6) o := by
    rw [sumOut6, relocIdx_unidx]; rfl
  have hall : (I ++ (R ++ sumOut6)).all (keepsPtrs [.rsi]) = true := by
    rw [List.all_append, List.all_append, hR, show sumOut6.all (keepsPtrs [.rsi]) = true by decide +kernel, Bool.and_self,
      Bool.and_true, List.all_eq_true]
    intro i hi
    have := List.all_eq_true.mp hI i hi
    simp only [keepsPtrs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at this ⊢
    exact ⟨this.1, this.2.1⟩
  refine wp_unidx (rs := [.rsi]) (by simp) _ hall (.cons o₂ (.nil t)) ?_
  rw [List.map_append, List.map_append, hIo, hRo, hO, WP.block_append_iff]
  rw [← hJ, WP.block_append_iff] at h'
  exact wp_unptr (rs := sumRegs) (by simp) _ hI (.two a₂ b₂) h'

private theorem addIn6_keeps : addIn6.all (keepsPtrs sumRegs) = true := by decide +kernel
private theorem subIn6_keeps : subIn6.all (keepsPtrs sumRegs) = true := by decide +kernel
private theorem addRed6_keeps : addRed6.all (keepsPtrs [.rsi]) = true := by decide +kernel
private theorem subRed6_keeps : subRed6.all (keepsPtrs [.rsi]) = true := by decide +kernel

/-- `vg_p384_add`'s call runs as `addR`. -/
theorem addCall6_wp {f : String} {M : Mod} (h6 : M.n = 6) (hmo : M.mo = sumMod6.mo) (hsp : M.sparse = true)
    {o a b : Nat} (ho : o < 2 ^ 31) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) {s : State} {Q : State → Prop}
    (h : ∀ t, Keeps sumRegs s t → WP isa (.block (addR M o a b)) t Q) :
    WP isa (mulCall f addFn6 o a b).inline s Q := by
  refine sumCall_wp (J := loads (low 6) a ++ ([.alu32 .xor (top 6) (.reg (top 6))] : List Instr) ++
      chain .add .adc (low 6) b) addIn6_keeps addRed6_keeps (by rw [addIn6, reloc_unptr]; rfl) rfl rfl ho ha hb
    fun t k => ?_
  have e : addR M o a b = (loads (low 6) a ++ ([.alu32 .xor (top 6) (.reg (top 6))] : List Instr) ++
      chain .add .adc (low 6) b) ++ (addRed6 ++ stores (low 6) o) := by
    have hc : csub M (low 6) (top 6) = csub sumMod6 (low 6) (top 6) := by
      simp only [csub, csubS, hsp, hmo, show sumMod6.sparse = true from rfl]; rfl
    simp only [addR, h6, hc, addRed6, List.append_assoc]
  rw [← e]
  exact h t k

/-- `vg_p384_sub`'s call runs as `sub384`. -/
theorem subCall6_wp {f : String} {o a b : Nat} (ho : o < 2 ^ 31) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) {s : State}
    {Q : State → Prop} (h : ∀ t, Keeps sumRegs s t → WP isa (.block (sub384 o a b)) t Q) :
    WP isa (mulCall f subFn6 o a b).inline s Q := by
  refine sumCall_wp (J := loads (low 6) a ++ chain .sub .sbb (low 6) b) subIn6_keeps subRed6_keeps
    (by rw [subIn6, reloc_unptr]; rfl) rfl rfl ho ha hb fun t k => ?_
  have e : sub384 o a b = (loads (low 6) a ++ chain .sub .sbb (low 6) b) ++ (subRed6 ++ stores (low 6) o) := by
    simp only [sub384, subRed6, List.append_assoc]
  rw [← e]
  exact h t k

/-- `lowArgs`' offsets are within an immediate's reach. -/
theorem lowArgs6_lt {o a b : Nat} (h : lowArgs 6 o a b = true) : o < 2 ^ 31 ∧ a < 2 ^ 31 ∧ b < 2 ^ 31 := by
  simp only [lowArgs, show ¬ (6 = 9) by decide, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  simp only [fnTmp6] at h
  obtain ⟨⟨ho, ha⟩, hb⟩ := h
  exact ⟨by omega_using [ho], by omega_using [ha], by omega_using [hb]⟩

/-- What an operation keeps, from what it keeps of a state whose argument registers differ. -/
theorem opKeep_of_args {M : Mod} (h6 : M.n = 6) {base : Addr} {o : Nat} {s t s' : State} (k : Keeps sumRegs s t)
    (h : OpKeep M base o t s') : OpKeep M base o s s' :=
  ⟨fun r hr => (h.gpr r hr).trans (k.1 r fun hc => hr (h6 ▸ (by decide : ∀ r ∈ sumRegs, r ∈ clob 6) r hc)),
    h.rd.trans k.2.2.1, h.wr.trans k.2.2.2, fun x hx ht => (h.mem x hx ht).trans (congrFun k.2.1 x)⟩

/-- `sumOf`'s cases. -/
theorem sumOf_some {M : Mod} {sub : Bool} {f : String} {body : Prog isa} (h : sumOf M sub = some (f, body)) :
    M.n = 6 ∧ M.sparse = true ∧ M.mo = sumMod6.mo ∧ body = if sub then subFn6 else addFn6 := by
  unfold sumOf at h
  split at h
  · rename_i hc
    refine ⟨hc.1, hc.2.1, hc.2.2.2.2, ?_⟩
    cases sub <;> (cases h; rfl)
  · cases h

/-- Where the products are not calls, neither are the sums. -/
theorem sumOf_none {M : Mod} (h : callOf M = none) (sub : Bool) : sumOf M sub = none := by
  unfold sumOf
  split
  · rename_i hc
    exact absurd h (by simp [callOf, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1])
  · rfl

variable {f : String} {body : Prog isa} {s : State} {base : Addr} {Z : Nat} {M : Mod} {m o a b : Nat}

/-- A sum by a call (`sumOf`), inlined: as the inline sum (`add_ok`). -/
theorem addCall_ok (hc : sumOf M false = some (f, body)) (hs : Scr s base Z) (hM : ModOkW M Z m s.mem base)
    (hlow : lowArgs M.n o a b = true) (ho : o + 8 * M.n ≤ Z) (ha : a + 8 * M.n ≤ Z) (hb : b + 8 * M.n ≤ Z)
    (hAB : wordsVal s.mem base a M.n + wordsVal s.mem base b M.n < 2 * m) :
    WP isa (mulCall f body o a b).inline s fun s' => OpKeep M base o s s' ∧
      wordsVal s'.mem base o M.n = (wordsVal s.mem base a M.n + wordsVal s.mem base b M.n) % m := by
  obtain ⟨h6, hsp, hmo, rfl⟩ := sumOf_some hc
  obtain ⟨lo, la, lb⟩ := lowArgs6_lt (h6 ▸ hlow)
  refine addCall6_wp h6 hmo hsp lo la lb fun t k => ?_
  rw [← k.2.1] at hM hAB ⊢
  exact WP.mono (addR_ok (hs.of_keeps k (by decide)) hM (by omega_using [h6]) ho ha hb hAB)
    fun s' ⟨k', e⟩ => ⟨opKeep_of_args h6 k k', e⟩

/-- A difference by a call (`sumOf`), inlined: as the inline difference (`sub_ok`). -/
theorem subCall_ok (hc : sumOf M true = some (f, body)) (hs : Scr s base Z) (hM : ModOkW M Z m s.mem base)
    (hlow : lowArgs M.n o a b = true) (ho : o + 8 * M.n ≤ Z) (ha : a + 8 * M.n ≤ Z) (hb : b + 8 * M.n ≤ Z)
    (hA : wordsVal s.mem base a M.n < m) (hB : wordsVal s.mem base b M.n < m) :
    WP isa (mulCall f body o a b).inline s fun s' => OpKeep M base o s s' ∧
      wordsVal s'.mem base o M.n = (wordsVal s.mem base a M.n + m - wordsVal s.mem base b M.n) % m := by
  obtain ⟨h6, hsp, -, rfl⟩ := sumOf_some hc
  obtain ⟨-, hm⟩ := Mod.ok_sparse hM.red hsp
  obtain ⟨lo, la, lb⟩ := lowArgs6_lt (h6 ▸ hlow)
  refine subCall6_wp lo la lb fun t k => ?_
  rw [← k.2.1] at hA hB ⊢
  exact WP.mono (sub384_ok (hs.of_keeps k (by decide)) h6 hm ho ha hb hA hB)
    fun s' ⟨k', e⟩ => ⟨opKeep_of_args h6 k k', e⟩

end VG.Proof.Weierstrass.X86_64.Mont
