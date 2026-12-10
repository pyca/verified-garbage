module

import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelectY
public import VerifiedGarbage.Proof.Weierstrass.Unch
public import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelectPass
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Weierstrass.Words
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
public import VerifiedGarbage.Proof.Framework.X86_64.CallInline

/-!
# The comb from tables in memory on x86-64: the selection

The entry of table `j` for the magnitude `a` in `r8`, in constant time: the
pass over the table (`selPass_ok`, `TCombSelectPass.lean`, or with AVX2
`selPassY_ok`, `TCombSelectY.lean`: `selPassV_ok`) leaves piece `c` of entry
`a` (zero for `a = 0`) at `E.x + 16 c`, then `selOne_ok` sets `y = R` for
`a = 0` and `Z = R` unless `a = 0` (`select_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono)

/-- The words the selection stores: those of entry `a` of the table at `X`
if `1 ≤ a ≤ H`, else zero. -/
theorem accVal_word {mem mem' : Mem} {base X : Addr} {n a H o : Nat}
    (h : ∀ c < n, mem'.readW (off base (o + 16 * c)) 128 = accVal mem X (16 * n) (16 * ·) a H c) :
    ∀ i < 2 * n, word mem' base (o + 8 * i) =
      if 1 ≤ a ∧ a ≤ H then word mem X (16 * n * (a - 1) + 8 * i) else 0 := by
  intro i hi
  obtain ⟨c, q, hq, rfl⟩ : ∃ c q, q < 2 ∧ i = 2 * c + q := ⟨i / 2, i % 2, Nat.mod_lt _ (by decide), by omega_arith⟩
  have e := readW_extract mem' (off base (o + 16 * c)) (w := 128) (k := 8 * q) (n := 8) (by omega_arith)
  rw [show 8 * 8 = 64 from rfl, off, Offset.add_add, show o + 16 * c + 8 * q = o + 8 * (2 * c + q) by omega_arith] at e
  rw [Mont.word, off, ← e, h c (by omega_arith), accVal]
  split
  · have e2 := readW_extract mem (X + BitVec.ofNat 64 (16 * n * (a - 1) + 16 * c)) (w := 128)
      (k := 8 * q) (n := 8) (by omega_arith)
    rw [show 8 * 8 = 64 from rfl, Offset.add_add] at e2
    rw [e2, Mont.word, off]
    rw [show 16 * n * (a - 1) + 16 * c + 8 * q = 16 * n * (a - 1) + 8 * (2 * c + q) by omega_arith]
  · simp

/-- Word `q < 2` of a stored accumulator: that of its piece of entry `a` of
the table at `X` if `1 ≤ a ≤ H`, else zero. -/
theorem accVal_word1 {mem mem' : Mem} {base X : Addr} {st : Nat} {po : Nat → Nat} {a H c o q : Nat}
    (h : mem'.readW (off base o) 128 = accVal mem X st po a H c) (hq : q < 2) :
    word mem' base (o + 8 * q) = if 1 ≤ a ∧ a ≤ H then word mem X (st * (a - 1) + po c + 8 * q) else 0 := by
  have e := readW_extract mem' (off base o) (w := 128) (k := 8 * q) (n := 8) (by omega_arith)
  rw [show 8 * 8 = 64 from rfl, off, Offset.add_add] at e
  rw [Mont.word, off, ← e, h, accVal]
  split
  · have e2 := readW_extract mem (X + BitVec.ofNat 64 (st * (a - 1) + po c)) (w := 128)
      (k := 8 * q) (n := 8) (by omega_arith)
    rw [show 8 * 8 = 64 from rfl, Offset.add_add] at e2
    rw [e2, Mont.word, off]
  · simp

/-- `rcx` all ones if `r8 = a` is zero, else zero. -/
theorem isZero_ok (s : State) {a : Nat} (ha : a < 2 ^ 64) (h8 : s.gpr .r8 = BitVec.ofNat 64 a) :
    WP isa (.block [.mov .rcx (.reg .r8), .alu .cmp .rcx (.imm 1), .alu .sbb .rcx (.reg .rcx)]) s fun t =>
      t.gpr .rcx = bmask (decide (a = 0)) ∧ Keeps [.rcx] s t ∧ t.xmm = s.xmm := by
  crun [h8, RegUpd.xmm_setReg, RegUpd.xmm_arithFlags]
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · have h1 : (BitVec.signExtend 64 (1 : BitVec 32)).toNat = 1 := by decide
    have hx : decide ((BitVec.ofNat 64 a).toNat < 1) = decide (a = 0) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]; exact decide_eq_decide.mpr (by omega_arith)
    rw [BitVec.sub_self, h1, hx]
    cases decide (a = 0) <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]

/-- `rax = w`, in the shortest way. -/
theorem wordLoadX_ok (s : State) (w : BitVec 64) :
    WP isa (.block [wordLoad w.toNat]) s fun t => t.gpr .rax = w ∧ Keeps [.rax] s t ∧ t.xmm = s.xmm := by
  apply WP.of_runBlock
  unfold wordLoad
  by_cases h0 : w.toNat = 0
  · simp only [h0, ite_true, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu32_xor_self,
      Option.some.injEq, exists_eq_left', RegUpd.gpr_setReg_self]
    refine ⟨(BitVec.eq_of_toNat_eq h0).symm, ⟨fun r hr => ?_, rfl, rfl, rfl⟩, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_setReg_of_ne _ _ hr, RegUpd.gpr_arithFlags]
  · by_cases h32 : w.toNat < 2 ^ 32
    · simp only [h0, h32, ite_true, ite_false, runBlock_cons, runStep_some, runBlock_nil, exec, readSrc32,
        Option.map_some, State.setReg32, Option.some.injEq, exists_eq_left', RegUpd.gpr_setReg_self]
      refine ⟨BitVec.eq_of_toNat_eq ?_, ⟨fun r hr => ?_, rfl, rfl, rfl⟩, rfl⟩
      · rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt w.isLt]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        simp only [RegUpd.gpr_setReg_of_ne _ _ hr]
    · simp only [h0, h32, ite_false, runBlock_cons, runStep_some, runBlock_nil, exec,
        Option.some.injEq, exists_eq_left', RegUpd.gpr_setReg_self]
      refine ⟨by simp, ⟨fun r hr => ?_, rfl, rfl, rfl⟩, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [RegUpd.gpr_setReg_of_ne _ _ hr]

/-- `[y + 8 i] |= wordOf v i & rcx` for `i < k`, through `rax`. -/
theorem orSteps_ok {base : Addr} {size v y : Nat} {M : BitVec 64} : ∀ k, ∀ (s : State), Scr s base size →
    s.gpr .rcx = M → y + 8 * k ≤ size →
    WP isa (.block ((List.range k).flatMap fun i => [wordLoad (wordOf v i).toNat, .alu .and .rax (.reg .rcx),
        .alu .or .rax (.mem (sc (y + 8 * i))), .store (sc (y + 8 * i)) .rax])) s fun t =>
      (∀ i < k, word t.mem base (y + 8 * i) = (wordOf v i &&& M) ||| word s.mem base (y + 8 * i)) ∧
      KeepRegs [.rax] s t ∧ Outside base y (8 * k) s.mem t.mem ∧ t.xmm = s.xmm
  | 0, s, _, _, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), ⟨fun _ _ => rfl, rfl, rfl⟩,
      Outside.refl _ _ _ _, rfl⟩
  | k + 1, s, hs, hc, hk => by
    have hn := hs.nowrap
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (orSteps_ok k s hs hc (by omega_arith)) fun s₁ ⟨e₁, k₁, O₁, x₁⟩ => ?_
    have hs₁ := hs.of_keepRegs k₁ (by decide)
    have hc₁ : s₁.gpr .rcx = M := by rw [k₁.gpr _ (by decide), hc]
    refine WP.mono (show WP isa (.block [wordLoad (wordOf v k).toNat, .alu .and .rax (.reg .rcx),
        .alu .or .rax (.mem (sc (y + 8 * k))), .store (sc (y + 8 * k)) .rax]) s₁ (fun s₂ =>
        s₂.mem = s₁.mem.writeW (off base (y + 8 * k)) ((wordOf v k &&& M) ||| word s₁.mem base (y + 8 * k)) ∧
          KeepRegs [.rax] s₁ s₂ ∧ s₂.xmm = s₁.xmm) by
      rw [← List.singleton_append, WP.block_append_iff]
      refine WP.mono (wordLoadX_ok s₁ _) fun s₀ ⟨r₀, k₀, x₀⟩ => ?_
      have hs₀ := hs₁.of_keeps k₀ (by decide)
      have hc₀ : s₀.gpr .rcx = M := by rw [k₀.1 _ (by decide), hc₁]
      apply WP.of_runBlock
      simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, State.load64,
        State.store64, ea_sc, hc₀, r₀, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.rd_setReg,
        RegUpd.wr_setReg, RegUpd.mem_setReg, RegUpd.rd_arithFlags, RegUpd.wr_arithFlags,
        RegUpd.mem_arithFlags, RegUpd.xmm_setReg, RegUpd.xmm_arithFlags, reduceCtorEq, ite_true,
        ite_false, hs₀.rdi, ld_sc hs₀ (d := y + 8 * k) (by omega_arith), st_sc hs₀ (d := y + 8 * k) (by omega_arith),
        Option.bind_some, Option.some.injEq, exists_eq_left']
      refine ⟨by rw [k₀.2.1], ⟨fun r hr => ?_, k₀.2.2.1, k₀.2.2.2⟩, x₀⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [RegUpd.gpr_setReg_of_ne _ _ hr, RegUpd.gpr_arithFlags]
      exact k₀.1 r (by simpa using hr)) fun s₂ ⟨m₂, k₂, x₂⟩ => ?_
    have O₂ : Outside base (y + 8 * k) 8 s₁.mem s₂.mem := by
      rw [m₂]; exact writeW_outside _ _ _ (by omega_arith)
    refine ⟨fun i hi => ?_, k₁.trans k₂,
      (O₁.mono (Nat.le_refl _) (by omega_arith)).trans (O₂.mono (by omega_arith) (by omega_arith)), x₂.trans x₁⟩
    rcases Nat.lt_or_ge i k with h | h
    · rw [O₂.word (by omega_arith) (by omega_arith), e₁ i h]
    · obtain rfl : i = k := by omega_arith
      rw [m₂, word_writeW_self, O₁.word (by omega_arith) (by omega_arith)]

/-- `[z + 8 i] = wordOf v i & rcx` for `i < k`, through `rax`. -/
theorem andSteps_ok {base : Addr} {size v z : Nat} {M : BitVec 64} : ∀ k, ∀ (s : State), Scr s base size →
    s.gpr .rcx = M → z + 8 * k ≤ size →
    WP isa (.block ((List.range k).flatMap fun i => [wordLoad (wordOf v i).toNat, .alu .and .rax (.reg .rcx),
        .store (sc (z + 8 * i)) .rax])) s fun t =>
      (∀ i < k, word t.mem base (z + 8 * i) = wordOf v i &&& M) ∧
      KeepRegs [.rax] s t ∧ Outside base z (8 * k) s.mem t.mem ∧ t.xmm = s.xmm
  | 0, s, _, _, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), ⟨fun _ _ => rfl, rfl, rfl⟩,
      Outside.refl _ _ _ _, rfl⟩
  | k + 1, s, hs, hc, hk => by
    have hn := hs.nowrap
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (andSteps_ok k s hs hc (by omega_arith)) fun s₁ ⟨e₁, k₁, O₁, x₁⟩ => ?_
    have hs₁ := hs.of_keepRegs k₁ (by decide)
    have hc₁ : s₁.gpr .rcx = M := by rw [k₁.gpr _ (by decide), hc]
    refine WP.mono (show WP isa (.block [wordLoad (wordOf v k).toNat, .alu .and .rax (.reg .rcx),
        .store (sc (z + 8 * k)) .rax]) s₁ (fun s₂ =>
        s₂.mem = s₁.mem.writeW (off base (z + 8 * k)) (wordOf v k &&& M) ∧
          KeepRegs [.rax] s₁ s₂ ∧ s₂.xmm = s₁.xmm) by
      rw [← List.singleton_append, WP.block_append_iff]
      refine WP.mono (wordLoadX_ok s₁ _) fun s₀ ⟨r₀, k₀, x₀⟩ => ?_
      have hs₀ := hs₁.of_keeps k₀ (by decide)
      have hc₀ : s₀.gpr .rcx = M := by rw [k₀.1 _ (by decide), hc₁]
      apply WP.of_runBlock
      simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, State.store64, ea_sc,
        hc₀, r₀, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.rd_setReg, RegUpd.wr_setReg,
        RegUpd.mem_setReg, RegUpd.rd_arithFlags, RegUpd.wr_arithFlags, RegUpd.mem_arithFlags,
        RegUpd.xmm_setReg, RegUpd.xmm_arithFlags, reduceCtorEq, ite_true, ite_false, hs₀.rdi,
        st_sc hs₀ (d := z + 8 * k) (by omega_arith), Option.bind_some, Option.some.injEq,
        exists_eq_left']
      refine ⟨by rw [k₀.2.1], ⟨fun r hr => ?_, k₀.2.2.1, k₀.2.2.2⟩, x₀⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [RegUpd.gpr_setReg_of_ne _ _ hr, RegUpd.gpr_arithFlags]
      exact k₀.1 r (by simpa using hr)) fun s₂ ⟨m₂, k₂, x₂⟩ => ?_
    have O₂ : Outside base (z + 8 * k) 8 s₁.mem s₂.mem := by
      rw [m₂]; exact writeW_outside _ _ _ (by omega_arith)
    refine ⟨fun i hi => ?_, k₁.trans k₂,
      (O₁.mono (Nat.le_refl _) (by omega_arith)).trans (O₂.mono (by omega_arith) (by omega_arith)), x₂.trans x₁⟩
    rcases Nat.lt_or_ge i k with h | h
    · rw [O₂.word (by omega_arith) (by omega_arith), e₁ i h]
    · obtain rfl : i = k := by omega_arith
      rw [m₂, word_writeW_self]

/-- `rcx = ~rcx`. -/
theorem notMask_ok (s : State) {b : Bool} (hc : s.gpr .rcx = bmask b) :
    WP isa (.block [.alu .xor .rcx (.imm (-1))]) s fun t =>
      t.gpr .rcx = bmask (!b) ∧ Keeps [.rcx] s t ∧ t.xmm = s.xmm := by
  crun [hc, RegUpd.xmm_setReg, RegUpd.xmm_arithFlags]
  refine ⟨by cases b <;> decide, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]

/-- `y |= R` if the magnitude `r8 = a` is zero, and `Z = R` unless it is, word
by word, through `rax` and `rcx`. -/
theorem selOne_ok (K : TCombCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {a : Nat}
    (ha : a < 2 ^ 64) (h8 : s.gpr .r8 = BitVec.ofNat 64 a) (hy : K.E.y + 8 * K.M.n ≤ size)
    (hz : K.E.z + 8 * K.M.n ≤ size) (hyz : K.E.y + 8 * K.M.n ≤ K.E.z ∨ K.E.z + 8 * K.M.n ≤ K.E.y) :
    WP isa (.block K.selOne) s fun t =>
      (∀ i < K.M.n, word t.mem base (K.E.y + 8 * i) =
        (wordOf K.one i &&& bmask (decide (a = 0))) ||| word s.mem base (K.E.y + 8 * i)) ∧
      (∀ i < K.M.n, word t.mem base (K.E.z + 8 * i) = wordOf K.one i &&& bmask (!decide (a = 0))) ∧
      KeepRegs [.rax, .rcx] s t ∧ Unch base [(K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n)] s.mem t.mem ∧
      t.xmm = s.xmm := by
  have hn := hs.nowrap
  unfold TCombCfg.selOne
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (isZero_ok s ha h8) fun s₁ ⟨c₁, k₁, x₁⟩ => ?_
  have hs₁ := hs.of_keeps k₁ (by decide)
  refine WP.mono (orSteps_ok K.M.n s₁ hs₁ c₁ hy) fun s₂ ⟨e₂, k₂, O₂, x₂⟩ => ?_
  have hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (notMask_ok s₂ (b := decide (a = 0)) (by rw [k₂.gpr _ (by decide), c₁]))
    fun s₃ ⟨c₃, k₃, x₃⟩ => ?_
  have hs₃ := hs₂.of_keeps k₃ (by decide)
  refine WP.mono (andSteps_ok K.M.n s₃ hs₃ c₃ hz) fun t ⟨e₄, k₄, O₄, x₄⟩ =>
    ⟨fun i hi => ?_, e₄, ?_, ?_, by rw [x₄, x₃, x₂, x₁]⟩
  · rw [O₄.word (by omega_arith) (by omega_arith), k₃.2.1, e₂ i hi, k₁.2.1]
  · exact ((Keeps.regs k₁).mono (by decide)).trans ((k₂.mono (by decide)).trans
      (((Keeps.regs k₃).mono (by decide)).trans (k₄.mono (by decide))))
  · have U := ((O₂.unch.trans (show Unch base [] s₂.mem s₃.mem by rw [k₃.2.1]; exact Unch.refl _ _ _)).trans
      O₄.unch)
    rw [k₁.2.1] at U
    exact U.mono fun w hw => by simp only [List.append_nil, List.mem_append] at hw; simp only [List.mem_cons,
      List.not_mem_nil, or_false]; rcases hw with hw | hw <;> simp only [List.mem_singleton] at hw <;>
      simp [hw]

/-- Numbers with the same words. -/
theorem wordsVal_congr₂ {m m' : Mem} {b b' : Addr} : ∀ (o o' k : Nat),
    (∀ i < k, word m' b' (o' + 8 * i) = word m b (o + 8 * i)) → wordsVal m' b' o' k = wordsVal m b o k
  | _, _, 0, _ => rfl
  | o, o', k + 1, h => by
    have h0 := h 0 (by omega_arith)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    rw [wordsVal, wordsVal, h0, wordsVal_congr₂ (o + 8) (o' + 8) k fun i hi => by
      rw [show o + 8 + 8 * i = o + 8 * (i + 1) by omega_arith, show o' + 8 + 8 * i = o' + 8 * (i + 1) by omega_arith]
      exact h (i + 1) (by omega_arith)]

theorem Unch.split {base : Addr} {o k : Nat} {m m' : Mem} (h : Unch base [(o, 2 * k)] m m') :
    Unch base [(o, k), (o + k, k)] m m' := fun x hx => h x fun w hw => by
  simp only [List.mem_singleton] at hw; subst hw
  have h1 := hx _ (List.mem_cons_self ..)
  have h2 := hx _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  dsimp only at h1 h2 ⊢; omega_arith

/-- What the selection leaves: in `E`, entry `a`'s `x` and `y` (of the table
at `X`, in `mem`) and `R` if `a ≥ 1`, else `(0, R, 0)`. -/
structure SelPostM (K : TCombCfg) (base : Addr) (mem : Mem) (s : State) (a : Nat) (X : Addr) (t : State) :
    Prop where
  x : wordsVal t.mem base K.E.x K.M.n = if 1 ≤ a then wordsVal mem X (16 * K.M.n * (a - 1)) K.M.n else 0
  y : wordsVal t.mem base K.E.y K.M.n =
    if 1 ≤ a then wordsVal mem X (16 * K.M.n * (a - 1) + 8 * K.M.n) K.M.n else K.one
  z : wordsVal t.mem base K.E.z K.M.n = if 1 ≤ a then K.one else 0
  keep : KeepRegs [.rax, .rcx, .rdx] s t
  unch : Unch base [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n)] s.mem t.mem

/-- `SelPostM` from the table in the memory of the selection's start. -/
abbrev SelPost (K : TCombCfg) (base : Addr) (s : State) (a : Nat) (X : Addr) (t : State) : Prop :=
  SelPostM K base s.mem s a X t

theorem bv_and_or_true (x y : BitVec 64) : (x &&& bmask true) ||| y = x ||| y := by
  rw [show bmask true = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
theorem bv_and_or_false (x y : BitVec 64) : (x &&& bmask false) ||| y = y := by
  rw [show bmask false = 0 from rfl]; simp
theorem bv_and_true (x : BitVec 64) : x &&& bmask true = x := by
  rw [show bmask true = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
theorem bv_or_zero (x : BitVec 64) : x ||| 0 = x := by simp
theorem bv_and_false (x : BitVec 64) : x &&& bmask false = 0 := by
  rw [show bmask false = 0 from rfl]; simp

/-- The words of `v < 2^(64 k)`, word by word, are `v`. -/
theorem wordsVal_wordOf {m : Mem} {b : Addr} {o k v : Nat} (hv : v < 2 ^ (64 * k))
    (h : ∀ i < k, word m b (o + 8 * i) = wordOf v i) : wordsVal m b o k = v :=
  wordsVal_of_shifts m b o k v hv h

/-- Zero words. -/
theorem wordsVal_zeros {m : Mem} {b : Addr} {o k : Nat} (h : ∀ i < k, word m b (o + 8 * i) = 0) :
    wordsVal m b o k = 0 :=
  wordsVal_of_shifts m b o k 0 (Nat.two_pow_pos _) fun i hi => by rw [h i hi, Nat.zero_shiftRight]; rfl

/-- The end of the selection, from the pieces of entry `a` (zero for `a = 0`)
of the table at `X` in `mem` at `E.x + 16 c` and the magnitude in `r8`:
`selOne`, and `E` as `SelPostM` says. -/
theorem selFinish_ok (K : TCombCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (hexy : K.E.y = K.E.x + 8 * K.M.n) (hy : K.E.y + 8 * K.M.n ≤ size)
    (hz : K.E.z + 8 * K.M.n ≤ size) (hxz : K.E.x + 16 * K.M.n ≤ K.E.z ∨ K.E.z + 8 * K.M.n ≤ K.E.x)
    (hone : K.one < 2 ^ (64 * K.M.n)) {mem : Mem} {X : Addr} {a : Nat} (h8 : s.gpr .r8 = BitVec.ofNat 64 a)
    (ha : a ≤ K.H) (hH : K.H < 2 ^ 31)
    (a₂ : ∀ c < K.M.n, s.mem.readW (off base (K.E.x + 16 * c)) 128 = accVal mem X (16 * K.M.n) (16 * ·) a K.H c) :
    WP isa (.block K.selOne) s (SelPostM K base mem s a X) := by
  have hnw := hs.nowrap
  refine WP.mono (selOne_ok K hs (by omega_arith) h8 hy hz (by omega_arith)) fun t ⟨ey, ez, k₃, U₃, _⟩ => ?_
  have W := accVal_word a₂
  have hxw : ∀ i < K.M.n, word t.mem base (K.E.x + 8 * i) = word s.mem base (K.E.x + 8 * i) := fun i hi =>
    U₃.word (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> dsimp only <;> omega_arith) (by omega_arith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases h1 : 1 ≤ a
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      exact wordsVal_congr₂ _ _ _ fun i hi => by
        rw [hxw i hi, W i (by omega_arith), ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, ha⟩)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      exact wordsVal_zeros fun i hi => by
        rw [hxw i hi, W i (by omega_arith), ite_eq_right_of_eq_false _ _ (eq_false (by omega_arith))]
  · have hyw : ∀ i < K.M.n, word s.mem base (K.E.y + 8 * i) =
        if 1 ≤ a ∧ a ≤ K.H then word mem X (16 * K.M.n * (a - 1) + 8 * K.M.n + 8 * i) else 0 := fun i hi => by
      rw [hexy, show K.E.x + 8 * K.M.n + 8 * i = K.E.x + 8 * (K.M.n + i) by omega_arith, W _ (by omega_arith),
        show 16 * K.M.n * (a - 1) + 8 * (K.M.n + i) = 16 * K.M.n * (a - 1) + 8 * K.M.n + 8 * i by omega_arith]
    by_cases h1 : 1 ≤ a
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      exact wordsVal_congr₂ _ _ _ fun i hi => by
        rw [ey i hi, hyw i hi, ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, ha⟩),
          decide_eq_false (show ¬ a = 0 by omega_arith), bv_and_or_false]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      exact wordsVal_wordOf hone fun i hi => by
        rw [ey i hi, hyw i hi, ite_eq_right_of_eq_false _ _ (eq_false (by omega_arith)),
          decide_eq_true (show a = 0 by omega_arith), bv_and_or_true, bv_or_zero]
  · by_cases h1 : 1 ≤ a
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      exact wordsVal_wordOf hone fun i hi => by
        rw [ez i hi, decide_eq_false (show ¬ a = 0 by omega_arith), Bool.not_false, bv_and_true]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      exact wordsVal_zeros fun i hi => by
        rw [ez i hi, decide_eq_true (show a = 0 by omega_arith), Bool.not_true, bv_and_false]
  · exact k₃.mono (by decide)
  · exact U₃.mono fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with h | h <;> simp [h]

/-! ### The pass as a loop (`selPassLoop`) -/

/-- `rcx` all ones if `r8 = a` is `rax = m`, else zero. -/
theorem raxMask_ok (s : State) {m a : Nat} (hm : m < 2 ^ 64) (ha : a < 2 ^ 64)
    (hx : s.gpr .rax = BitVec.ofNat 64 m) (h8 : s.gpr .r8 = BitVec.ofNat 64 a) :
    WP isa (.block [.mov .rcx (.reg .rax), .alu .xor .rcx (.reg .r8), .alu .cmp .rcx (.imm 1),
        .alu .sbb .rcx (.reg .rcx)]) s fun t =>
      t.gpr .rcx = bmask (decide (a = m)) ∧ Keeps [.rcx] s t ∧ t.xmm = s.xmm := by
  crun [hx, h8, RegUpd.xmm_setReg, RegUpd.xmm_arithFlags]
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · have h1 : (BitVec.signExtend 64 (1 : BitVec 32)).toNat = 1 := by decide
    have hx : decide ((BitVec.ofNat 64 m ^^^ BitVec.ofNat 64 a).toNat < 1) = decide (a = m) := by
      refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => ?_⟩
      · have e0 : BitVec.ofNat 64 m ^^^ BitVec.ofNat 64 a = 0 :=
          BitVec.eq_of_toNat_eq ((Nat.lt_one_iff.mp h).trans rfl)
        have e := BitVec.xor_eq_zero_iff.mp e0
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt ha] at this
        exact this.symm
      · subst h; rw [BitVec.xor_self, BitVec.toNat_zero]; decide
    rw [BitVec.sub_self, h1, hx]
    cases decide (a = m) <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]

/-- The table's address a step of `st` bytes on, `rax = m + 2`, and `ZF` for
`m + 2 = H + 1`. -/
theorem selAdvance_ok (s : State) {m H st : Nat} {X : Addr} (hm : m + 1 ≤ H) (hH : H + 1 < 2 ^ 31)
    (hst : st < 2 ^ 31) (hx : s.gpr .rax = BitVec.ofNat 64 (m + 1))
    (hd : s.gpr .rdx = X + BitVec.ofNat 64 (st * m)) :
    WP isa (.block [.alu .add .rdx (.imm (BitVec.ofNat 32 st)), .alu .add .rax (.imm 1),
        .alu .cmp .rax (.imm (BitVec.ofNat 32 (H + 1)))]) s fun t =>
      t.gpr .rax = BitVec.ofNat 64 (m + 2) ∧ t.gpr .rdx = X + BitVec.ofNat 64 (st * (m + 1)) ∧
      t.zf = some (decide (m + 2 = H + 1)) ∧ Keeps [.rax, .rdx] s t ∧ t.xmm = s.xmm := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, Option.bind_some,
    Option.some.injEq, exists_eq_left', RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hx, hd, inc_eq,
    ite_true, ite_false, reduceCtorEq, RegUpd.zf_arithFlags, cmp_eq (i := m + 1) (N := H + 1) (by omega_arith) hH,
    imm32_sext hst, RegUpd.xmm_setReg, RegUpd.xmm_arithFlags]
  refine ⟨trivial, ?_, trivial, ⟨fun r hr => ?_, rfl, rfl, rfl⟩, trivial⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.1, hr.2, ite_false]

/-- The registers an iteration of `selPassLoop` writes. -/
abbrev selLoopX (np : Nat) (r : XReg) : Prop := (∃ c < np, r = selAcc c) ∨ r = .xmm14 ∨ r = .xmm15

/-- `selPassLoop`'s invariant after `m` entries of the table at `X`, from `s₀`:
`rax = m + 1`, `rdx` entry `m + 1`'s address, and the accumulators
`accVal … m`. -/
structure SelLoopInv (s₀ : State) (X : Addr) (st np : Nat) (po : Nat → Nat) (a m : Nat) (t : State) : Prop where
  rax : t.gpr .rax = BitVec.ofNat 64 (m + 1)
  rdx : t.gpr .rdx = X + BitVec.ofNat 64 (st * m)
  acc : ∀ c < np, t.xmm (selAcc c) = accVal s₀.mem X st po a m c
  keep : XKeep [.rax, .rcx, .rdx] (selLoopX np) s₀ t

/-- An iteration of `selPassLoop`: entry `m + 1` of the table at `X` kept in
the accumulators under the mask of `r8 = a`. -/
theorem selIter_ok {s₀ t : State} {X : Addr} {H st np a m : Nat} {po : Nat → Nat} (hn : np ≤ 14)
    (hm : m + 1 ≤ H) (hH : H + 1 < 2 ^ 31) (hst : st < 2 ^ 31) (ha : a < 2 ^ 31)
    (h8 : s₀.gpr .r8 = BitVec.ofNat 64 a)
    (hr : ∀ e < H, ∀ c < np, InRegions (s₀.rd ++ s₀.wr) (X + BitVec.ofNat 64 (st * e + po c)) 16)
    (I : SelLoopInv s₀ X st np po a m t) :
    WP isa (.block (selLoopBody H st np po)) t fun u =>
      SelLoopInv s₀ X st np po a (m + 1) u ∧ u.zf = some (decide (m + 2 = H + 1)) := by
  obtain h8t : t.gpr .r8 = BitVec.ofNat 64 a := by rw [I.keep.gpr _ (by decide), h8]
  obtain e : selLoopBody H st np po =
      ([.mov .rcx (.reg .rax), .alu .xor .rcx (.reg .r8), .alu .cmp .rcx (.imm 1), .alu .sbb .rcx (.reg .rcx)] ++
        [.xop (.movq .xmm15 .rcx), .xop (.bin .punpcklqdq .xmm15 .xmm15)] : List Instr) ++
      ((List.range np).flatMap fun c =>
        [.movdquLoad .xmm14 (tblAt (0 * (1 - 1) + po c)), .xop (.bin .pand .xmm14 .xmm15),
          .xop (.bin .por (selAcc c) .xmm14)] : List Instr) ++
      ([.alu .add .rdx (.imm (BitVec.ofNat 32 st)), .alu .add .rax (.imm 1),
        .alu .cmp .rax (.imm (BitVec.ofNat 32 (H + 1)))] : List Instr) := by
    simp only [selLoopBody, Nat.sub_self, Nat.zero_mul, Nat.zero_add, List.cons_append, List.nil_append]
  rw [e, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (raxMask_ok t (m := m + 1) (by omega_arith) (by omega_arith) I.rax h8t) fun t₁ ⟨c₁, k₁, x₁⟩ => ?_
  refine WP.mono (dupMask_ok t₁ c₁) fun t₂ ⟨x₂, k₂⟩ => ?_
  obtain hd₂ : t₂.gpr .rdx = X + BitVec.ofNat 64 (st * m) := by
    rw [k₂.gpr _ List.not_mem_nil, k₁.1 _ (by decide), I.rdx]
  obtain hm₂ : t₂.mem = s₀.mem := by rw [k₂.mem, k₁.2.1, I.keep.mem]
  refine WP.mono (selSteps_ok (st := 0) (m := 1) (po := po) hn np (Nat.le_refl _) t₂ hd₂
      (fun c hc => by
        rw [k₂.rd, k₂.wr, k₁.2.2.1, k₁.2.2.2, I.keep.rd, I.keep.wr, Nat.sub_self, Nat.zero_mul,
          Nat.zero_add, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hr m (by omega_arith) c hc)) fun t₃ ⟨a₃, k₃⟩ => ?_
  obtain hx₃ : t₃.gpr .rax = BitVec.ofNat 64 (m + 1) := by
    rw [k₃.gpr _ List.not_mem_nil, k₂.gpr _ List.not_mem_nil, k₁.1 _ (by decide), I.rax]
  obtain hd₃ : t₃.gpr .rdx = X + BitVec.ofNat 64 (st * m) := by rw [k₃.gpr _ List.not_mem_nil, hd₂]
  refine WP.mono (selAdvance_ok t₃ hm hH hst hx₃ hd₃) fun u ⟨xu, du, zu, ku, xmu⟩ => ⟨⟨xu, du, fun c hc => ?_, ?_⟩, zu⟩
  · rw [xmu, a₃ c (by omega_arith), ite_eq_left_of_eq_true _ _ (eq_true hc), x₂,
      k₂.xmm _ (fun h => (selAcc_ne c (by omega_arith)).2 h), x₁, I.acc c hc, hm₂,
      Nat.sub_self, Nat.zero_mul, Nat.zero_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain e := accVal_step s₀.mem X st po a (m + 1) c (Nat.succ_pos m)
    rw [Nat.add_sub_cancel] at e
    exact e
  · refine ⟨fun r hr => ?_, by rw [ku.2.1, k₃.mem, hm₂], by rw [ku.2.2.1, k₃.rd, k₂.rd, k₁.2.2.1, I.keep.rd],
      by rw [ku.2.2.2, k₃.wr, k₂.wr, k₁.2.2.2, I.keep.wr], fun r hr => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [ku.1 r (by simp [hr.1, hr.2.2]), k₃.gpr r List.not_mem_nil, k₂.gpr r List.not_mem_nil,
        k₁.1 r (by simp [hr.2.1]), I.keep.gpr r (by simp [hr.1, hr.2.1, hr.2.2])]
    · simp only [selLoopX, not_or] at hr
      rw [xmu, k₃.xmm r (by rintro (h | h); exacts [hr.1 h, hr.2.1 h]), k₂.xmm r hr.2.2, x₁,
        I.keep.xmm r (by simp only [selLoopX, not_or]; exact hr)]

/-- `selPassLoop` whose pieces are `16` bytes apart from `d` (`po c = d + 16 c`):
as `selPassAt_ok`, entries `1 … H` of the table at `rdx = X` kept under the
masks of `r8 = a` and stored to the `16 np` bytes at `o + d`, through `rax`,
`rcx` and `rdx`. -/
theorem selPassLoop_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {X : Addr}
    {a o st np d H : Nat} {po : Nat → Nat} (hn : np ≤ 14) (hH1 : 1 ≤ H) (hH : H + 1 < 2 ^ 31)
    (hst : st < 2 ^ 31) (ha : a < 2 ^ 31)
    (h8 : s.gpr .r8 = BitVec.ofNat 64 a) (hx : s.gpr .rdx = X) (hpo : ∀ c < np, po c = d + 16 * c)
    (hr : ∀ e < H, ∀ c < np, InRegions (s.rd ++ s.wr) (X + BitVec.ofNat 64 (st * e + po c)) 16)
    (hE : o + d + 16 * np ≤ size) :
    WP isa (selPassLoop o H st np po) s fun t =>
      (∀ c < np, t.mem.readW (off base (o + d + 16 * c)) 128 = accVal s.mem X st po a H c) ∧
      Outside base (o + d) (16 * np) s.mem t.mem ∧ KeepRegs [.rax, .rcx, .rdx] s t := by
  have e : ((List.range np).map fun c => Instr.movdquStore (sc (o + po c)) (selAcc c)) =
      (List.range np).map fun c => .movdquStore (sc (o + d + 16 * c)) (selAcc c) :=
    List.map_congr_left fun c hc => by rw [hpo c (List.mem_range.mp hc), Nat.add_assoc]
  unfold selPassLoop
  rw [e]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (clearAcc_ok np hn s) fun s₁ ⟨a₁, k₁⟩ => ?_
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc32, State.setReg32, Option.map_some,
    Option.some.injEq, exists_eq_left']
  -- `rax = 1` from `mov eax, 1`, the zero extension of the immediate.
  obtain hone : ((1 : BitVec 32)).setWidth 64 = BitVec.ofNat 64 (0 + 1) := by decide
  refine WP.seq (WP.mono (countLoop_ok (n := H) (Q := fun t => SelLoopInv s X st np po a H t)
    (Inv := fun r t => SelLoopInv s X st np po a (H - r) t)
    (fun r t h1 h2 I => WP.mono (selIter_ok (m := H - r) hn (by omega_arith) hH hst ha h8 hr I)
      fun u ⟨I', z⟩ => ⟨by rw [show H - (r - 1) = H - r + 1 by omega_arith]; exact I', by
        rw [z]; exact congrArg some (decide_eq_decide.mpr (by omega_arith))⟩)
    (fun t I => by rw [Nat.sub_zero] at I; exact I) hH1 ?_) fun s₂ I₂ => ?_)
  · rw [Nat.sub_self]
    refine ⟨by rw [RegUpd.gpr_setReg_self, hone], ?_, fun c hc => ?_, ?_⟩
    · rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), k₁.gpr _ List.not_mem_nil, hx, Nat.mul_zero, BitVec.add_zero]
    · rw [RegUpd.xmm_setReg, a₁ c hc, accVal, ite_eq_right_of_eq_false _ _ (eq_false (by omega_arith))]
    · refine ⟨fun r hr => ?_, by rw [RegUpd.mem_setReg, k₁.mem], by rw [RegUpd.rd_setReg, k₁.rd],
        by rw [RegUpd.wr_setReg, k₁.wr], fun r hr => ?_⟩
      · rw [RegUpd.gpr_setReg_of_ne _ _ (fun h => hr (by simp [h])), k₁.gpr r List.not_mem_nil]
      · rw [RegUpd.xmm_setReg, k₁.xmm r fun ⟨c, hc, h⟩ => hr (Or.inl ⟨c, hc, h⟩)]
  · have hs₂ : Scr s₂ base size := hs.of_keepRegs ⟨I₂.keep.gpr, I₂.keep.rd, I₂.keep.wr⟩ (by decide)
    refine WP.mono (storeAcc_ok (o := o + d) np s₂ hs₂ hE) fun t ⟨a₃, O₃, g₃, r₃, w₃, _⟩ =>
      ⟨fun c hc => by rw [a₃ c hc, I₂.acc c hc], by rw [I₂.keep.mem] at O₃; exact O₃,
        ⟨fun r hr => by rw [g₃, I₂.keep.gpr r hr], by rw [r₃, I₂.keep.rd], by rw [w₃, I₂.keep.wr]⟩⟩

/-- The entry of table `rbx = j` for the magnitude `r8 = a ≤ H` into `E`:
selected from the table at `T + j · tblBytes`, the static `tsym`'s address
plus `j` tables. -/
theorem select_ok (K : TCombCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (hn : 1 ≤ K.M.n ∧ K.M.n ≤ 14) (hH : K.H < 2 ^ 31) (htb : K.tblBytes < 2 ^ 31)
    (hexy : K.E.y = K.E.x + 8 * K.M.n) (hy : K.E.y + 8 * K.M.n ≤ size) (hz : K.E.z + 8 * K.M.n ≤ size)
    (hxz : K.E.x + 16 * K.M.n ≤ K.E.z ∨ K.E.z + 8 * K.M.n ≤ K.E.x) (hone : K.one < 2 ^ (64 * K.M.n))
    {j a : Nat} {T : Addr} (hb : s.gpr .rbx = BitVec.ofNat 64 j) (h8 : s.gpr .r8 = BitVec.ofNat 64 a)
    (ha : a ≤ K.H) (hT : s.syms K.tsym = T)
    (hreg : InRegions (s.rd ++ s.wr) (T + BitVec.ofNat 64 (j * K.tblBytes)) K.tblBytes) :
    WP isa (.block K.select) s (SelPost K base s a (T + BitVec.ofNat 64 (j * K.tblBytes))) := by
  have hnw := hs.nowrap
  have htbe : K.tblBytes = 16 * K.M.n * K.H := rfl
  rw [TCombCfg.select, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (selSetup_ok K s hb hT htb) fun s₁ ⟨x₁, k₁, _, _⟩ => ?_
  have hs₁ := hs.of_keeps k₁ (by decide)
  have h8₁ : s₁.gpr .r8 = BitVec.ofNat 64 a := by rw [k₁.1 _ (by decide), h8]
  have hr : ∀ e < K.H, ∀ c < K.M.n, InRegions (s₁.rd ++ s₁.wr)
      (T + BitVec.ofNat 64 (j * K.tblBytes) + BitVec.ofNat 64 (16 * K.M.n * e + 16 * c)) 16 := by
    intro e he c hc
    rw [k₁.2.2.1, k₁.2.2.2]
    refine VG.CallLay.inRegions_sub hreg ?_ (by omega_arith)
    have := Nat.mul_le_mul_left (16 * K.M.n) (show e + 1 ≤ K.H by omega_arith)
    rw [Nat.mul_succ] at this; omega_arith
  refine WP.mono (selPassV_ok K hs₁ hn.2 hH (by omega_arith) h8₁ x₁ hr (by rw [k₁.2.2.1, k₁.2.2.2]; exact hreg) htb
    (by omega_arith)) fun s₂ ⟨a₂, O₂, k₂⟩ => ?_
  have hs₂ := hs₁.of_keepRegs k₂ (by decide)
  have h8₂ : s₂.gpr .r8 = BitVec.ofNat 64 a := by rw [k₂.gpr _ (by decide), h8₁]
  rw [k₁.2.1] at a₂
  refine WP.mono (selFinish_ok K hs₂ hexy hy hz hxz hone h8₂ ha hH a₂) fun t P => ⟨P.x, P.y, P.z, ?_, ?_⟩
  · exact ((Keeps.regs k₁).trans (k₂.mono (by decide))).trans P.keep
  · have U₂ : Unch base [(K.E.x, 8 * K.M.n), (K.E.x + 8 * K.M.n, 8 * K.M.n)] s.mem s₂.mem := by
      rw [← k₁.2.1]
      exact Unch.split (by rw [show 2 * (8 * K.M.n) = 16 * K.M.n by omega_arith]; exact O₂.unch)
    rw [← hexy] at U₂
    exact (U₂.trans P.unch).mono fun w hw => by
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with h | h | h | h | h <;> simp [h]

/-- `select_ok` for the selection as a loop (`selectLoop`, `selPassLoop_ok`). -/
theorem selectLoop_ok (K : TCombCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (hn : 1 ≤ K.M.n ∧ K.M.n ≤ 14) (hH : K.H < 2 ^ 31) (htb : K.tblBytes < 2 ^ 31)
    (hexy : K.E.y = K.E.x + 8 * K.M.n) (hy : K.E.y + 8 * K.M.n ≤ size) (hz : K.E.z + 8 * K.M.n ≤ size)
    (hxz : K.E.x + 16 * K.M.n ≤ K.E.z ∨ K.E.z + 8 * K.M.n ≤ K.E.x) (hone : K.one < 2 ^ (64 * K.M.n))
    {j a : Nat} {T : Addr} (hb : s.gpr .rbx = BitVec.ofNat 64 j) (h8 : s.gpr .r8 = BitVec.ofNat 64 a)
    (ha : a ≤ K.H) (hT : s.syms K.tsym = T)
    (hreg : InRegions (s.rd ++ s.wr) (T + BitVec.ofNat 64 (j * K.tblBytes)) K.tblBytes) :
    WP isa K.selectLoop s (SelPost K base s a (T + BitVec.ofNat 64 (j * K.tblBytes))) := by
  have hnw := hs.nowrap
  have htbe : K.tblBytes = 16 * K.M.n * K.H := rfl
  obtain hH1 : 1 ≤ K.H := Nat.one_le_two_pow
  obtain hH2 : K.H + 1 < 2 ^ 31 := by
    have : 16 * K.M.n * K.H ≥ 16 * K.H := Nat.mul_le_mul_right K.H (Nat.mul_le_mul_left 16 hn.1)
    omega_arith
  unfold TCombCfg.selectLoop
  refine WP.seq (WP.mono (selSetup_ok K s hb hT htb) fun s₁ ⟨x₁, k₁, _, _⟩ => ?_)
  have hs₁ := hs.of_keeps k₁ (by decide)
  have h8₁ : s₁.gpr .r8 = BitVec.ofNat 64 a := by rw [k₁.1 _ (by decide), h8]
  have hr : ∀ e < K.H, ∀ c < K.M.n, InRegions (s₁.rd ++ s₁.wr)
      (T + BitVec.ofNat 64 (j * K.tblBytes) + BitVec.ofNat 64 (16 * K.M.n * e + 16 * c)) 16 := by
    intro e he c hc
    rw [k₁.2.2.1, k₁.2.2.2]
    refine VG.CallLay.inRegions_sub hreg ?_ (by omega_arith)
    have := Nat.mul_le_mul_left (16 * K.M.n) (show e + 1 ≤ K.H by omega_arith)
    rw [Nat.mul_succ] at this; omega_arith
  refine WP.seq (WP.mono (selPassLoop_ok (d := 0) hs₁ hn.2 hH1 hH2 (by omega_arith) (by omega_arith) h8₁ x₁
    (fun c _ => (Nat.zero_add _).symm) hr (by rw [Nat.add_zero]; omega_arith)) fun s₂ ⟨a₂, O₂, k₂⟩ => ?_)
  simp only [Nat.add_zero] at a₂ O₂
  have hs₂ := hs₁.of_keepRegs k₂ (by decide)
  have h8₂ : s₂.gpr .r8 = BitVec.ofNat 64 a := by rw [k₂.gpr _ (by decide), h8₁]
  rw [k₁.2.1] at a₂
  refine WP.mono (selFinish_ok K hs₂ hexy hy hz hxz hone h8₂ ha hH a₂) fun t P => ⟨P.x, P.y, P.z, ?_, ?_⟩
  · exact ((Keeps.regs k₁).trans (k₂.mono (by decide))).trans P.keep
  · have U₂ : Unch base [(K.E.x, 8 * K.M.n), (K.E.x + 8 * K.M.n, 8 * K.M.n)] s.mem s₂.mem := by
      rw [← k₁.2.1]
      exact Unch.split (by rw [show 2 * (8 * K.M.n) = 16 * K.M.n by omega_arith]; exact O₂.unch)
    rw [← hexy] at U₂
    exact (U₂.trans P.unch).mono fun w hw => by
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with h | h | h | h | h <;> simp [h]

/-- The selection the comb runs (`withSel`): the loop (`selectLoop_ok`) or
the code written out (`select_ok`). -/
theorem selectV_ok (K : TCombCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (hn : 1 ≤ K.M.n ∧ K.M.n ≤ 14) (hH : K.H < 2 ^ 31) (htb : K.tblBytes < 2 ^ 31)
    (hexy : K.E.y = K.E.x + 8 * K.M.n) (hy : K.E.y + 8 * K.M.n ≤ size) (hz : K.E.z + 8 * K.M.n ≤ size)
    (hxz : K.E.x + 16 * K.M.n ≤ K.E.z ∨ K.E.z + 8 * K.M.n ≤ K.E.x) (hone : K.one < 2 ^ (64 * K.M.n))
    {j a : Nat} {T : Addr} (hb : s.gpr .rbx = BitVec.ofNat 64 j) (h8 : s.gpr .r8 = BitVec.ofNat 64 a)
    (ha : a ≤ K.H) (hT : s.syms K.tsym = T)
    (hreg : InRegions (s.rd ++ s.wr) (T + BitVec.ofNat 64 (j * K.tblBytes)) K.tblBytes) :
    WP isa (if K.loopSel then K.selectLoop else .block K.select) s
      (SelPost K base s a (T + BitVec.ofNat 64 (j * K.tblBytes))) := by
  split
  · exact selectLoop_ok K hs hn hH htb hexy hy hz hxz hone hb h8 ha hT hreg
  · exact select_ok K hs hn hH htb hexy hy hz hxz hone hb h8 ha hT hreg

/-- `pre`, then the comb's selection (`withSel`), from what `pre` leaves. -/
theorem WP.withSel {K : TCombCfg} {pre : List Instr} {s : State} {Q : State → Prop}
    (h : WP isa (.block pre) s fun s₁ => WP isa (if K.loopSel then K.selectLoop else .block K.select) s₁ Q) :
    WP isa (K.withSel pre) s Q := by
  unfold TCombCfg.withSel
  split
  · rename_i hl
    exact WP.seq (WP.mono h fun s₁ h₁ => by rw [ite_eq_left_of_eq_true _ _ (eq_true hl)] at h₁; exact h₁)
  · rename_i hl
    exact WP.block_append (WP.mono h fun s₁ h₁ => by rw [ite_eq_right_of_eq_false _ _ (eq_false hl)] at h₁; exact h₁)

/-- The selection calls nothing: inlining leaves it. -/
theorem inline_withSel (K : TCombCfg) (pre : List Instr) : (K.withSel pre).inline = K.withSel pre := by
  unfold TCombCfg.withSel TCombCfg.selectLoop selPassLoop
  split <;> rfl

/-- `inline_withSel` under the choice of the comb's step. -/
theorem inline_selChoice (K : TCombCfg) (b : Bool) (pre l : List Instr) :
    (if b then (.block l : Prog isa) else K.withSel pre).inline = if b then .block l else K.withSel pre := by
  cases b
  · exact inline_withSel K pre
  · rfl

end VG.Proof.Weierstrass.X86_64
