module
public import VerifiedGarbage.Proof.Argon2.Spec
public import VerifiedGarbage.Impl.Argon2.X86.Compress
public import VerifiedGarbage.Proof.Framework.X86.Exec
public import VerifiedGarbage.Proof.Sha512.X86.Rounds
import VerifiedGarbage.Proof.Blake2.X86.CompressB.Body
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86.SseDword
import VerifiedGarbage.Proof.Framework.X86.Sse
import VerifiedGarbage.Proof.Framework.X86.SseRegUpd
import VerifiedGarbage.Proof.Framework.X86.Reduce
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Argon2.Permutation
public import VerifiedGarbage.Proof.Argon2.Contract
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86.Wp

@[expose] public section
namespace VG.Proof.Argon2.X86
open VG VG.X86 VG.Spec.Argon2
open VG.Proof.Sha512.X86 (rd64)

/-- Two words: those of a register, the low one first. -/
abbrev Two := Word × Word

/-- The register that holds two words. -/
def pr (w : Two) : BitVec 128 := w.2 ++ w.1

theorem qword_pr_0 (w : Two) : qword (pr w) 0 = w.1 := by
  simp only [pr, qword, Nat.mul_zero, BitVec.extractLsb'_append_eq_right]

theorem qword_pr_1 (w : Two) : qword (pr w) 1 = w.2 := by
  simp only [pr, qword, Nat.mul_one, BitVec.extractLsb'_append_eq_left]

theorem pr_paddq (a b : Two) : XBinOp.eval .paddq (pr a) (pr b) = pr (a.1 + b.1, a.2 + b.2) := by
  simp only [XBinOp.eval, qword_pr_0, qword_pr_1]; rfl

theorem getLsbD_pr (w : Two) (i : Nat) :
    (pr w).getLsbD i = if i < 64 then w.1.getLsbD i else w.2.getLsbD (i - 64) := by
  rw [pr, BitVec.getLsbD_append]

theorem pr_pxor (a b : Two) : XBinOp.eval .pxor (pr a) (pr b) = pr (a.1 ^^^ b.1, a.2 ^^^ b.2) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [XBinOp.eval, BitVec.getLsbD_xor, getLsbD_pr]
  split <;> rfl

theorem pr_punpcklqdq (a b : Two) : XBinOp.eval .punpcklqdq (pr a) (pr b) = pr (a.1, b.1) := by
  simp only [XBinOp.eval, qword_pr_0]; rfl

theorem pr_punpckhqdq (a b : Two) : XBinOp.eval .punpckhqdq (pr a) (pr b) = pr (a.2, b.2) := by
  simp only [XBinOp.eval, qword_pr_1]; rfl

theorem pr_psrlq (a : Two) {n : Nat} (hn : (BitVec.ofNat 8 n).toNat = n) (h : n ≤ 63) :
    XShiftOp.eval .psrlq (pr a) (BitVec.ofNat 8 n) = pr (a.1 >>> n, a.2 >>> n) := by
  simp only [XShiftOp.eval, hn, Nat.not_lt.mpr h, ite_false, qword_pr_0, qword_pr_1]; rfl

theorem pr_psllq (a : Two) {n : Nat} (hn : (BitVec.ofNat 8 n).toNat = n) (h : n ≤ 63) :
    XShiftOp.eval .psllq (pr a) (BitVec.ofNat 8 n) = pr (a.1 <<< n, a.2 <<< n) := by
  simp only [XShiftOp.eval, hn, Nat.not_lt.mpr h, ite_false, qword_pr_0, qword_pr_1]; rfl

theorem dword_pr_0 (a : Two) : dword (pr a) 0 = a.1.extractLsb' 0 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getLsbD_dword, getLsbD_pr, BitVec.getLsbD_extractLsb', show 32 * 0 + i < 64 by omega_using [hi], ite_true,
    Nat.mul_zero]

theorem dword_pr_1 (a : Two) : dword (pr a) 1 = a.1.extractLsb' 32 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getLsbD_dword, getLsbD_pr, BitVec.getLsbD_extractLsb', show 32 * 1 + i < 64 by omega_using [hi], ite_true,
    Nat.mul_one]

theorem dword_pr_2 (a : Two) : dword (pr a) 2 = a.2.extractLsb' 0 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getLsbD_dword, getLsbD_pr, BitVec.getLsbD_extractLsb', show ¬ 32 * 2 + i < 64 by omega_using [], ite_false,
    show 32 * 2 + i - 64 = 0 + i by omega_using []]

theorem dword_pr_3 (a : Two) : dword (pr a) 3 = a.2.extractLsb' 32 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getLsbD_dword, getLsbD_pr, BitVec.getLsbD_extractLsb', show ¬ 32 * 3 + i < 64 by omega_using [], ite_false,
    show 32 * 3 + i - 64 = 32 + i by omega_using []]

theorem low32 (x : Word) : (x.extractLsb' 0 32).setWidth 64 = x &&& 0xffffffff := by
  rw [show x.extractLsb' 0 32 = x.setWidth 32 by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, Nat.zero_add],
    BitVec.setWidth_eq_append (by decide)]
  exact (BitVec.and_setWidth_allOnes 32 32 x).symm

theorem pr_pmuludq (a b : Two) : pmuludq (pr a) (pr b) =
    pr ((a.1 &&& 0xffffffff) * (b.1 &&& 0xffffffff), (a.2 &&& 0xffffffff) * (b.2 &&& 0xffffffff)) := by
  simp only [pmuludq, dword_pr_0, dword_pr_2, low32]; rfl

/-- `a + b + 2 · lo(a) · lo(b)`, as the code adds it up. -/
theorem addMul_eq (a b : Word) :
    a + b + ((a &&& 0xffffffff) * (b &&& 0xffffffff) + (a &&& 0xffffffff) * (b &&& 0xffffffff)) =
      Spec.Argon2.addMul a b := by
  rw [← BitVec.two_mul, Spec.Argon2.addMul, BitVec.mul_assoc]; rfl

theorem swap32 (x : Word) : x.extractLsb' 0 32 ++ x.extractLsb' 32 32 = x.rotateRight 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_rotateRight, hi]
  by_cases h : i < 32
  · simp [h]
  · simp [h, show i - 32 < 32 by omega_using [hi]]

theorem ofDwords_pr (a b c d : BitVec 32) : ofDwords a b c d = pr (b ++ a, d ++ c) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getLsbD_ofDwords, getLsbD_pr, BitVec.getLsbD_append]
  by_cases h1 : i < 32
  · simp only [h1, show i < 64 by omega_using [h1], ite_true]
  by_cases h2 : i < 64
  · simp only [h1, h2, show i - 32 < 32 by omega_using [h2, h1], ite_true, ite_false]
  · simp only [h1, h2, show ¬ i - 32 < 32 by omega_using [h2], ite_false, show i - 32 - 32 = i - 64 by omega_using []]

theorem pr_pshufd_b1 (a : Two) : shufDwords (pr a) 0xb1 = pr (a.1.rotateRight 32, a.2.rotateRight 32) := by
  rw [shufDwords_b1, ofDwords_pr, dword_pr_0, dword_pr_1, dword_pr_2, dword_pr_3, swap32, swap32]

theorem halves (x : Word) : x.extractLsb' 32 32 ++ x.extractLsb' 0 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 32
  · simp [h]
  · simp [h, show i - 32 < 32 by omega_using [hi], show 32 + (i - 32) = i by omega_using [h]]

theorem pr_pshufd_4e (a : Two) : shufDwords (pr a) 0x4e = pr (a.2, a.1) := by
  rw [show shufDwords (pr a) 0x4e = ofDwords (dword (pr a) 2) (dword (pr a) 3) (dword (pr a) 0) (dword (pr a) 1) from rfl,
    ofDwords_pr, dword_pr_0, dword_pr_1, dword_pr_2, dword_pr_3, halves, halves]

theorem getLsbD_word_pr (a : Two) {k r : Nat} (hr : r < 16) :
    (word (pr a) k).getLsbD r = if k < 4 then a.1.getLsbD (16 * k + r) else a.2.getLsbD (16 * (k - 4) + r) := by
  rw [getLsbD_word _ _ _ hr, getLsbD_pr]
  by_cases h : k < 4
  · simp only [h, show 16 * k + r < 64 by omega_using [h, hr], ite_true]
  · simp only [h, show ¬ 16 * k + r < 64 by omega_using [h], ite_false, show 16 * k + r - 64 = 16 * (k - 4) + r by omega_using [h]]

theorem rot16 (x : Word) {k r : Nat} (hk : k < 4) (hr : r < 16) :
    (x.rotateRight 16).getLsbD (16 * k + r) = x.getLsbD (16 * ((k + 1) % 4) + r) := by
  simp only [BitVec.getLsbD_rotateRight, Nat.reduceMod, Nat.reduceSub]
  by_cases h : k = 3
  · subst h
    simp only [show ¬ 16 * 3 + r < 48 by omega_using [], show 16 * 3 + r < 64 by omega_using [hr], ite_false, decide_true, Bool.true_and,
      show 16 * 3 + r - 48 = 16 * ((3 + 1) % 4) + r by omega_using []]
  · simp only [show 16 * k + r < 48 by omega_using [hk, h, hr], ite_true,
      show 16 + (16 * k + r) = 16 * ((k + 1) % 4) + r by omega_using [hk, h]]

theorem word_shuf39 (x : BitVec 128) {k : Nat} (hk : k < 8) :
    word (shufHighWords (shufLowWords x 0x39) 0x39) k =
      word x (if k < 4 then (k + 1) % 4 else 4 + (k - 4 + 1) % 4) := by
  simp only [shufHighWords, word_ofWords _ hk]
  match k, hk with
  | 0, _ => ?_
  | 1, _ => ?_
  | 2, _ => ?_
  | 3, _ => ?_
  | 4, _ => ?_
  | 5, _ => ?_
  | 6, _ => ?_
  | 7, _ => ?_
  | _ + 8, h => exact absurd h (by omega_using [])
  all_goals
    simp (disch := decide) only [↓reduceIte, Nat.reduceLT, Nat.reduceSub, Nat.reduceMul, Nat.reduceMod,
      Nat.reduceAdd, BitVec.reduceExtractLsb', BitVec.reduceToNat, shufLowWords, word_ofWords]

theorem pr_pshufw_39 (a : Two) :
    shufHighWords (shufLowWords (pr a) 0x39) 0x39 = pr (a.1.rotateRight 16, a.2.rotateRight 16) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 16 ∧ i = 16 * k + r :=
    ⟨i / 16, i % 16, Nat.mod_lt _ (by decide), (Nat.div_add_mod _ _).symm⟩
  have hk : k < 8 := by omega_using [hi]
  rw [← getLsbD_word _ _ _ hr, ← getLsbD_word _ _ _ hr, word_shuf39 _ hk, getLsbD_word_pr _ hr, getLsbD_word_pr _ hr]
  by_cases h : k < 4
  · simp only [h, ite_true, Nat.mod_lt _ (show 0 < 4 by decide), rot16 _ h hr]
  · simp only [h, ite_false, show ¬ 4 + (k - 4 + 1) % 4 < 4 by omega_using [], Nat.add_sub_cancel_left,
      rot16 _ (show k - 4 < 4 by omega_using [hk]) hr]

theorem rotr24 (x : Word) : x >>> 24 ^^^ x <<< 40 = x.rotateRight 24 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_rotateRight,
    Nat.reduceMod, Nat.reduceSub, hi, decide_true, Bool.true_and]
  by_cases h : i < 40
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge x (24 + i) (by omega_using [h])]

theorem rotr63 (x : Word) : x >>> 63 ^^^ (x + x) = x.rotateRight 63 := by
  rw [show x + x = x <<< 1 by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rw [Nat.pow_one, Nat.mul_two]]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_rotateRight,
    Nat.reduceMod, Nat.reduceSub, hi, decide_true, Bool.true_and]
  by_cases h : i < 1
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge x (63 + i) (by omega_using [h])]

/-! ## GB -/

/-- GB on both words of four registers. -/
def mix2 (a b c d : Two) : Two × Two × Two × Two :=
  let x := mix a.1 b.1 c.1 d.1
  let y := mix a.2 b.2 c.2 d.2
  ((x.1, y.1), (x.2.1, y.2.1), (x.2.2.1, y.2.2.1), (x.2.2.2, y.2.2.2))

theorem mcdt_setXmm (s : State) (r : XReg) (v : BitVec 128) : (s.setXmm r v).mcdt = s.mcdt := rfl

/-- The state is `s` but for the XMM registers. -/
structure XOnly (s t : State) : Prop where
  gpr : t.gpr = s.gpr
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  mcdt : t.mcdt = s.mcdt

theorem XOnly.trans {s t u : State} (h : XOnly s t) (h' : XOnly t u) : XOnly s u :=
  ⟨h'.gpr.trans h.gpr, h'.mem.trans h.mem, h'.rd.trans h.rd, h'.wr.trans h.wr, h'.mcdt.trans h.mcdt⟩

/-- `t` is `s` but for the XMM register `d`, which holds `v`, and temporaries. -/
structure Sets (s t : State) (d : XReg) (v : Two) : Prop where
  set : t.xmm d = pr v
  other : ∀ r, r ≠ d → r ≠ .xmm4 → r ≠ .xmm5 → t.xmm r = s.xmm r
  only : XOnly s t

theorem addMul_ok {a b : XReg} (ha4 : a ≠ .xmm4) (hb4 : b ≠ .xmm4) {s : State}
    (hm : 0 < s.mcdt) {A B : Two} (hA : s.xmm a = pr A) (hB : s.xmm b = pr B) :
    WP isa (.block (Impl.Argon2.X86.addMul a b)) s fun t =>
      Sets s t a (Spec.Argon2.addMul A.1 B.1, Spec.Argon2.addMul A.2 B.2) := by
  apply WP.of_runBlock
  have h4a := ha4.symm
  simp only [Impl.Argon2.X86.addMul, runBlock_cons, runStep_some, runBlock_nil, reduceExec, XOp.exec, mcdt_setXmm, hm,
    ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r h1 h4 _ => ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp only [RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne, not_false_eq_true, ha4, hb4, h4a,
      eval_movdqa, hA, hB, pr_paddq, pr_pmuludq, addMul_eq]
  · simp only [RegUpd.xmm_setXmm_of_ne, h1, h4, not_false_eq_true]

/-- `d := (d ^ a) >>> 32`, a shuffle. -/
theorem rot32_ok {d a : XReg} {s : State} {D A : Two} (hD : s.xmm d = pr D) (hA : s.xmm a = pr A) :
    WP isa (.block [.xop (.bin .pxor d a), .xop (.pshufd d d 0xb1)]) s fun t =>
      Sets s t d ((D.1 ^^^ A.1).rotateRight 32, (D.2 ^^^ A.2).rotateRight 32) := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, reduceExec, XOp.exec, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r h1 _ _ => ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp only [RegUpd.xmm_setXmm_self, hA, hD, pr_pxor, pr_pshufd_b1]
  · simp only [RegUpd.xmm_setXmm_of_ne, h1, not_false_eq_true]

/-- `d := (d ^ a) >>> 16`, a shuffle. -/
theorem rot16_ok {d a : XReg} {s : State} {D A : Two} (hD : s.xmm d = pr D) (hA : s.xmm a = pr A) :
    WP isa (.block [.xop (.bin .pxor d a), .xop (.pshuflw d d 0x39), .xop (.pshufhw d d 0x39)]) s fun t =>
      Sets s t d ((D.1 ^^^ A.1).rotateRight 16, (D.2 ^^^ A.2).rotateRight 16) := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, reduceExec, XOp.exec, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r h1 _ _ => ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp only [RegUpd.xmm_setXmm_self, hA, hD, pr_pxor, pr_pshufw_39]
  · simp only [RegUpd.xmm_setXmm_of_ne, h1, not_false_eq_true]

/-- `d := (d ^ a) >>> 24`, two shifts. -/
theorem rot24_ok {d a : XReg} (hd5 : d ≠ .xmm5) {s : State} {D A : Two} (hD : s.xmm d = pr D)
    (hA : s.xmm a = pr A) :
    WP isa (.block [.xop (.bin .pxor d a), .xop (.bin .movdqa .xmm5 d), .xop (.shift .psrlq d (BitVec.ofNat 8 24)),
      .xop (.shift .psllq .xmm5 (BitVec.ofNat 8 40)), .xop (.bin .pxor d .xmm5)]) s fun t =>
      Sets s t d ((D.1 ^^^ A.1).rotateRight 24, (D.2 ^^^ A.2).rotateRight 24) := by
  apply WP.of_runBlock
  have h5 := hd5.symm
  simp only [runBlock_cons, runStep_some, runBlock_nil, reduceExec, XOp.exec, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r h1 _ h5' => ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp only [RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne, not_false_eq_true, hd5, h5, eval_movdqa, hA, hD, pr_pxor,
      pr_psrlq _ (show (BitVec.ofNat 8 24).toNat = 24 from rfl) (by decide),
      pr_psllq _ (show (BitVec.ofNat 8 40).toNat = 40 from rfl) (by decide), rotr24]
  · simp only [RegUpd.xmm_setXmm_of_ne, h1, h5', not_false_eq_true]

/-- `d := (d ^ a) >>> 63`, a shift and an addition. -/
theorem rot63_ok {d a : XReg} (hd5 : d ≠ .xmm5) {s : State} {D A : Two} (hD : s.xmm d = pr D)
    (hA : s.xmm a = pr A) :
    WP isa (.block [.xop (.bin .pxor d a), .xop (.bin .movdqa .xmm5 d), .xop (.shift .psrlq d (BitVec.ofNat 8 63)),
      .xop (.bin .paddq .xmm5 .xmm5), .xop (.bin .pxor d .xmm5)]) s fun t =>
      Sets s t d ((D.1 ^^^ A.1).rotateRight 63, (D.2 ^^^ A.2).rotateRight 63) := by
  apply WP.of_runBlock
  have h5 := hd5.symm
  simp only [runBlock_cons, runStep_some, runBlock_nil, reduceExec, XOp.exec, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r h1 _ h5' => ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp only [RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne, not_false_eq_true, hd5, h5, eval_movdqa, hA, hD, pr_pxor,
      pr_paddq, pr_psrlq _ (show (BitVec.ofNat 8 63).toNat = 63 from rfl) (by decide), rotr63]
  · simp only [RegUpd.xmm_setXmm_of_ne, h1, h5', not_false_eq_true]

theorem gb_ok {a c : XReg} (ha1 : a ≠ .xmm1) (ha3 : a ≠ .xmm3) (ha4 : a ≠ .xmm4) (ha5 : a ≠ .xmm5)
    (hc1 : c ≠ .xmm1) (hc3 : c ≠ .xmm3) (hc4 : c ≠ .xmm4) (hc5 : c ≠ .xmm5) (hac : a ≠ c) {s : State}
    (hm : 0 < s.mcdt) {A B C D : Two} (hA : s.xmm a = pr A) (hB : s.xmm .xmm1 = pr B) (hC : s.xmm c = pr C)
    (hD : s.xmm .xmm3 = pr D) :
    WP isa (.block (Impl.Argon2.X86.gb a c)) s fun t =>
      t.xmm a = pr (mix2 A B C D).1 ∧ t.xmm .xmm1 = pr (mix2 A B C D).2.1 ∧
      t.xmm c = pr (mix2 A B C D).2.2.1 ∧ t.xmm .xmm3 = pr (mix2 A B C D).2.2.2 ∧
      (∀ r, r ≠ a → r ≠ .xmm1 → r ≠ c → r ≠ .xmm3 → r ≠ .xmm4 → r ≠ .xmm5 → t.xmm r = s.xmm r) ∧
      XOnly s t := by
  have h13 : XReg.xmm1 ≠ .xmm3 := by decide
  have h31 := h13.symm; have hca := hac.symm; have h1a := ha1.symm; have h3a := ha3.symm
  have h1c := hc1.symm; have h3c := hc3.symm
  have d14 : XReg.xmm1 ≠ .xmm4 := by decide
  have d15 : XReg.xmm1 ≠ .xmm5 := by decide
  have d34 : XReg.xmm3 ≠ .xmm4 := by decide
  have d35 : XReg.xmm3 ≠ .xmm5 := by decide
  unfold Impl.Argon2.X86.gb
  refine WP.block_append ((addMul_ok ha4 d14 hm hA hB).mono fun s₁ u₁ => ?_)
  have D₁ := (u₁.other _ h3a d34 d35).trans hD
  have C₁ := (u₁.other _ hca hc4 hc5).trans hC
  have B₁ := (u₁.other _ h1a d14 d15).trans hB
  refine WP.block_append ((rot32_ok D₁ u₁.set).mono fun s₂ u₂ => ?_)
  have A₂ := (u₂.other _ ha3 ha4 ha5).trans u₁.set
  have B₂ := (u₂.other _ h13 d14 d15).trans B₁
  have C₂ := (u₂.other _ hc3 hc4 hc5).trans C₁
  have o₂ := u₁.only.trans u₂.only
  refine WP.block_append ((addMul_ok hc4 d34 (o₂.mcdt ▸ hm) C₂ u₂.set).mono fun s₃ u₃ => ?_)
  have A₃ := (u₃.other _ hac ha4 ha5).trans A₂
  have B₃ := (u₃.other _ h1c d14 d15).trans B₂
  have D₃ := (u₃.other _ h3c d34 d35).trans u₂.set
  refine WP.block_append ((rot24_ok d15 B₃ u₃.set).mono fun s₄ u₄ => ?_)
  have A₄ := (u₄.other _ ha1 ha4 ha5).trans A₃
  have C₄ := (u₄.other _ hc1 hc4 hc5).trans u₃.set
  have D₄ := (u₄.other _ h31 d34 d35).trans D₃
  have o₄ := (o₂.trans u₃.only).trans u₄.only
  refine WP.block_append ((addMul_ok ha4 d14 (o₄.mcdt ▸ hm) A₄ u₄.set).mono fun s₅ u₅ => ?_)
  have B₅ := (u₅.other _ h1a d14 d15).trans u₄.set
  have C₅ := (u₅.other _ hca hc4 hc5).trans C₄
  have D₅ := (u₅.other _ h3a d34 d35).trans D₄
  refine WP.block_append ((rot16_ok D₅ u₅.set).mono fun s₆ u₆ => ?_)
  have A₆ := (u₆.other _ ha3 ha4 ha5).trans u₅.set
  have B₆ := (u₆.other _ h13 d14 d15).trans B₅
  have C₆ := (u₆.other _ hc3 hc4 hc5).trans C₅
  have o₆ := (o₄.trans u₅.only).trans u₆.only
  refine WP.block_append ((addMul_ok hc4 d34 (o₆.mcdt ▸ hm) C₆ u₆.set).mono fun s₇ u₇ => ?_)
  have A₇ := (u₇.other _ hac ha4 ha5).trans A₆
  have B₇ := (u₇.other _ h1c d14 d15).trans B₆
  have D₇ := (u₇.other _ h3c d34 d35).trans u₆.set
  refine (rot63_ok d15 B₇ u₇.set).mono fun s₈ u₈ => ?_
  refine ⟨(u₈.other _ ha1 ha4 ha5).trans A₇, u₈.set, (u₈.other _ hc1 hc4 hc5).trans u₇.set,
    (u₈.other _ h31 d34 d35).trans D₇, fun r ra r1 rc r3 r4 r5 => ?_, (o₆.trans u₇.only).trans u₈.only⟩
  rw [u₈.other r r1 r4 r5, u₇.other r rc r4 r5, u₆.other r r3 r4 r5, u₅.other r ra r4 r5, u₄.other r r1 r4 r5,
    u₃.other r rc r4 r5, u₂.other r r3 r4 r5, u₁.other r ra r4 r5]

/-! ## The steps -/

/-- Two words in each register, and the pairs in memory. -/
structure Pairs where
  x : XReg → Two
  f : Nat → Two

def upd {α : Type} [DecidableEq α] (g : α → Two) (a : α) (v : Two) : α → Two := fun b => if b = a then v else g b

/-- What a step computes. -/
def sem (P : Pairs) : Impl.Argon2.X86.Step → Pairs
  | .ld r i => { P with x := upd P.x r (P.f i) }
  | .st i r => { P with f := upd P.f i (P.x r) }
  | .mv r q => { P with x := upd P.x r (P.x q) }
  | .gb a c =>
    let m := mix2 (P.x a) (P.x .xmm1) (P.x c) (P.x .xmm3)
    { P with x := upd (upd (upd (upd P.x a m.1) .xmm1 m.2.1) c m.2.2.1) .xmm3 m.2.2.2 }
  | .cross p q => { P with x := upd (upd P.x p ((P.x p).2, (P.x q).1)) q ((P.x q).2, (P.x p).1) }

/-- The registers that hold words between steps: the others are temporaries. -/
def live (r : XReg) : Bool := r != .xmm4 && r != .xmm5

/-- A step uses the pairs in memory and the registers that hold words. -/
def okStep : Impl.Argon2.X86.Step → Bool
  | .ld r i | .st i r => live r && decide (i < 8)
  | .mv r q => live r && live q
  | .gb a c => live a && live c && a != .xmm1 && a != .xmm3 && c != .xmm1 && c != .xmm3 && a != c
  | .cross p q => live p && live q && p != q

/-- Where the pairs are. -/
def slot (p : BitVec 32) (stride i : Nat) : Region := ⟨addr p (i * stride), 16⟩

/-- `P` holds in `t`, reached from `s` by steps on the pairs at `p`. -/
structure Rep (p : BitVec 32) (stride : Nat) (s : State) (P : Pairs) (t : State) : Prop where
  xmm : ∀ r, live r = true → t.xmm r = pr (P.x r)
  pairs : ∀ i < 8, t.mem.readW (addr p (i * stride)) 128 = pr (P.f i)
  gpr : t.gpr = s.gpr
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  mcdt : t.mcdt = s.mcdt
  frame : Frame ((List.range 8).map (slot p stride)) s.mem t.mem

section
variable {p : BitVec 32} {stride : Nat} {s : State} (hesi : s.gpr .esi = p) (hm : 0 < s.mcdt)
  (hsep : ∀ i < 8, ∀ j < 8, i ≠ j → (slot p stride i).Disjoint (slot p stride j))
  (hacc : ∀ i < 8, InRegions s.wr (addr p (i * stride)) 16)
include hesi hm hsep hacc

theorem step_ok {o : Impl.Argon2.X86.Step} (ho : okStep o = true) {P : Pairs} {t : State}
    (h : Rep p stride s P t) :
    WP isa (.block (o.code stride)) t (Rep p stride s (sem P o)) := by
  have ne4 : ∀ {r}, live r = true → r ≠ .xmm4 := fun {r} h e => by subst e; exact absurd h (by decide)
  have ne5 : ∀ {r}, live r = true → r ≠ .xmm5 := fun {r} h e => by subst e; exact absurd h (by decide)
  have esi : t.gpr .esi = p := by rw [h.gpr, hesi]
  cases o with
  | ld r i =>
    simp only [okStep, Bool.and_eq_true, decide_eq_true_eq] at ho
    have hin : InRegions (t.rd ++ t.wr) (addr p (i * stride)) 16 := by
      rw [h.wr]; obtain ⟨q, hq, hc⟩ := hacc i ho.2; exact ⟨q, List.mem_append_right _ hq, hc⟩
    apply WP.of_runBlock
    simp only [Impl.Argon2.X86.Step.code, runBlock_cons, runStep_some, runBlock_nil, reduceExec, State.load128,
      Impl.Sha512.X86.at_, ea_mk, esi, hin, ite_true, Option.map_some, Option.some.injEq, exists_eq_left']
    refine ⟨fun q hq => ?_, h.pairs, h.gpr, h.rd, h.wr, h.mcdt, h.frame⟩
    simp only [sem, upd, RegUpd.xmm_setXmm]
    split
    · exact h.pairs i ho.2
    · exact h.xmm q hq
  | st i r =>
    simp only [okStep, Bool.and_eq_true, decide_eq_true_eq] at ho
    have hin : InRegions t.wr (addr p (i * stride)) 16 := by rw [h.wr]; exact hacc i ho.2
    apply WP.of_runBlock
    simp only [Impl.Argon2.X86.Step.code, runBlock_cons, runStep_some, runBlock_nil, reduceExec, State.store128,
      Impl.Sha512.X86.at_, ea_mk, esi, hin, ite_true, Option.some.injEq, exists_eq_left']
    refine ⟨h.xmm, fun j hj => ?_, h.gpr, h.rd, h.wr, h.mcdt,
      h.frame.writeW (List.mem_map.mpr ⟨i, List.mem_range.mpr ho.2, rfl⟩) _ (Region.contains_self _ _)⟩
    simp only [sem, upd]
    split
    · next e => subst e; exact (Mem.readW_writeW_self t.mem _ 16 _ (by decide)).trans (h.xmm r ho.1)
    · next e =>
      rw [((Frame.refl [slot p stride i] t.mem).writeW (List.mem_singleton_self _) (t.xmm r)
        (Region.contains_self _ _)).readW (r := slot p stride j) (Region.contains_self _ _)
        (fun q hq => by rw [List.mem_singleton.mp hq]; exact hsep j hj i ho.2 e) (by decide)]
      exact h.pairs j hj
  | mv r q =>
    simp only [okStep, Bool.and_eq_true] at ho
    apply WP.of_runBlock
    simp only [Impl.Argon2.X86.Step.code, runBlock_cons, runStep_some, runBlock_nil, reduceExec, XOp.exec,
      Option.some.injEq, exists_eq_left', eval_movdqa]
    refine ⟨fun a ha => ?_, h.pairs, h.gpr, h.rd, h.wr, h.mcdt, h.frame⟩
    simp only [sem, upd, RegUpd.xmm_setXmm]
    split
    · exact h.xmm q ho.2
    · exact h.xmm a ha
  | gb a c =>
    simp only [okStep, Bool.and_eq_true, bne_iff_ne, ne_eq] at ho
    obtain ⟨⟨⟨⟨⟨⟨la, lc⟩, a1⟩, a3⟩, c1⟩, c3⟩, ac⟩ := ho
    refine (gb_ok a1 a3 (ne4 la) (ne5 la) c1 c3 (ne4 lc) (ne5 lc) ac (h.mcdt ▸ hm) (h.xmm a la)
      (h.xmm _ (by decide)) (h.xmm c lc) (h.xmm _ (by decide))).mono fun u ⟨ea, e1, ec, e3, eo, k⟩ => ?_
    refine ⟨fun r hr => ?_, by rw [k.mem]; exact h.pairs, k.gpr.trans h.gpr, k.rd.trans h.rd, k.wr.trans h.wr,
      k.mcdt.trans h.mcdt, by rw [k.mem]; exact h.frame⟩
    simp only [sem, upd]
    split
    · next e => subst e; exact e3
    split
    · next e => subst e; exact ec
    split
    · next e => subst e; exact e1
    split
    · next e => subst e; exact ea
    · next n3 nc n1 na => rw [eo r na n1 nc n3 (ne4 hr) (ne5 hr)]; exact h.xmm r hr
  | cross a c =>
    simp only [okStep, Bool.and_eq_true, bne_iff_ne, ne_eq] at ho
    obtain ⟨⟨la, lc⟩, ac⟩ := ho
    have a5 := ne5 la; have c5 := ne5 lc; have h5a := a5.symm; have h5c := c5.symm; have hca := Ne.symm ac
    apply WP.of_runBlock
    simp only [Impl.Argon2.X86.Step.code, runBlock_cons, runStep_some, runBlock_nil, reduceExec, XOp.exec,
      Option.some.injEq, exists_eq_left']
    refine ⟨fun r hr => ?_, h.pairs, h.gpr, h.rd, h.wr, h.mcdt, h.frame⟩
    simp only [RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne, not_false_eq_true, a5, c5, h5a, h5c, ac, hca,
      eval_movdqa, h.xmm a la, h.xmm c lc, pr_pshufd_4e, pr_punpcklqdq, pr_punpckhqdq]
    simp only [RegUpd.xmm_setXmm, sem, upd, ne5 hr, ite_false]
    by_cases ea : r = a
    · subst ea; simp only [ac, ite_true, ite_false]
    by_cases ec : r = c
    · subst ec; simp only [ea, ite_true, ite_false]
    · simp only [ea, ec, ite_false]; exact h.xmm r hr

theorem steps_ok (l : List Impl.Argon2.X86.Step) (hl : l.all okStep = true) {P : Pairs} {t : State}
    (h : Rep p stride s P t) :
    WP isa (.block (l.flatMap (Impl.Argon2.X86.Step.code stride))) t (Rep p stride s (l.foldl sem P)) := by
  induction l generalizing P t with
  | nil => exact WP.block_nil h
  | cons o l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hl
    rw [List.flatMap_cons]
    exact WP.block_append ((step_ok hesi hm hsep hacc hl.1 h).mono fun u hu => ih hl.2 hu)

end

/-! ## P -/

/-- Pair `i` of sixteen words. -/
def pair (v : Vector Word 16) (i : Fin 8) : Two := (v[2 * i.val], v[2 * i.val + 1])

theorem fin16_val (n : Nat) : ((no_index (OfNat.ofNat n) : Fin 16) : Nat) = n % 16 := rfl

/-- The steps compute P. -/
theorem permuteSteps_eq (v : Vector Word 16) (P : Pairs) (h : ∀ i : Fin 8, P.f i.val = pair v i) (i : Fin 8) :
    (Impl.Argon2.X86.permuteSteps.foldl sem P).f i.val = pair (permute v) i := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  simp only [Fin.isValue, show ((0 : Fin 8) : Nat) = 0 from rfl, show ((1 : Fin 8) : Nat) = 1 from rfl,
    show ((2 : Fin 8) : Nat) = 2 from rfl, show ((3 : Fin 8) : Nat) = 3 from rfl,
    show ((4 : Fin 8) : Nat) = 4 from rfl, show ((5 : Fin 8) : Nat) = 5 from rfl,
    show ((6 : Fin 8) : Nat) = 6 from rfl, show ((7 : Fin 8) : Nat) = 7 from rfl] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [Impl.Argon2.X86.permuteSteps, List.foldl_cons, List.foldl_nil, sem, upd, reduceCtorEq, ite_true,
    ite_false, Nat.reduceEqDiff, h0, h1, h2, h3, h4, h5, h6, h7]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    simp (disch := decide) only [Fin.isValue, pair, permute, mix2, GB_get, Fin.getElem_fin, fin16_val, Nat.reduceMod,
      Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte, show ((0 : Fin 8) : Nat) = 0 from rfl, show ((1 : Fin 8) : Nat) = 1 from rfl,
      show ((2 : Fin 8) : Nat) = 2 from rfl, show ((3 : Fin 8) : Nat) = 3 from rfl,
      show ((4 : Fin 8) : Nat) = 4 from rfl, show ((5 : Fin 8) : Nat) = 5 from rfl,
      show ((6 : Fin 8) : Nat) = 6 from rfl, show ((7 : Fin 8) : Nat) = 7 from rfl]

/-! ## Blocks in memory -/

/-- Word `k` of the block at `a`. -/
def wd (m : Mem) (a : Addr) (k : Nat) : Word := m.readW (a + BitVec.ofNat 64 (8 * k)) 64

theorem blockAt_get (m : Mem) (a : Addr) {k : Nat} (hk : k < 128) : (blockAt m a)[k] = wd m a k := by
  simp only [blockAt, Vector.getElem_ofFn, wd, Mem.readW, BitVec.setWidth_eq]

theorem ofNat8 (a : Addr) (k : Nat) :
    a + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 8 = a + BitVec.ofNat 64 (8 * (k + 1)) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.mul_succ]

theorem extract_pr_0 (w : Two) : (pr w).extractLsb' (8 * 0) (8 * 8) = w.1 := qword_pr_0 w
theorem extract_pr_1 (w : Two) : (pr w).extractLsb' (8 * 8) (8 * 8) = w.2 := qword_pr_1 w

theorem pr_qword (x : BitVec 128) : pr (qword x 0, qword x 1) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getLsbD_pr, qword, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp only [h, ite_true, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add]
  · simp only [h, ite_false, show i - 64 < 64 by omega_using [hi], decide_true, Bool.true_and,
      show 64 * 1 + (i - 64) = i by omega_using [h]]

/-- Sixteen bytes are two words. -/
theorem readW_two (m : Mem) (a : Addr) (k : Nat) :
    m.readW (a + BitVec.ofNat 64 (8 * k)) 128 = pr (wd m a k, wd m a (k + 1)) := by
  rw [← pr_qword (m.readW _ 128)]
  have h0 := readW_extract m (a + BitVec.ofNat 64 (8 * k)) (w := 128) (k := 0) (n := 8) (by decide)
  have h1 := readW_extract m (a + BitVec.ofNat 64 (8 * k)) (w := 128) (k := 8) (n := 8) (by decide)
  rw [show ∀ x : Addr, x + BitVec.ofNat 64 0 = x from fun x => BitVec.add_zero x] at h0
  rw [ofNat8] at h1
  exact congrArg pr (Prod.ext h0 h1)

/-- Two words written, read back as words. -/
theorem wd_write (m : Mem) (a : Addr) (w : Two) {i k : Nat} (hi : 8 * i + 16 ≤ 2 ^ 63) (hk : 8 * k + 8 ≤ 2 ^ 63) :
    wd (m.writeW (a + BitVec.ofNat 64 (8 * i)) (pr w)) a k =
      if k = i then w.1 else if k = i + 1 then w.2 else wd m a k := by
  by_cases h0 : k = i
  · subst h0
    have := readW_writeW_inside m (a + BitVec.ofNat 64 (8 * k)) (pr w) (k := 0) (n := 8) (by decide) (by decide)
    rw [show ∀ x : Addr, x + BitVec.ofNat 64 0 = x from fun x => BitVec.add_zero x, extract_pr_0] at this
    simp only [ite_true]; exact this
  by_cases h1 : k = i + 1
  · subst h1
    have := readW_writeW_inside m (a + BitVec.ofNat 64 (8 * i)) (pr w) (k := 8) (n := 8) (by decide) (by decide)
    rw [ofNat8, extract_pr_1] at this
    simp only [h0, ite_true, ite_false]; exact this
  · simp only [h0, h1, ite_false]
    exact Mem.readW_writeW_sep (Offset.sep a (by omega_using [h0, h1]) (by omega_using [hk]) (by omega_using [hi])) (by decide)

/-- A write at another place of the block's allocation leaves a word unchanged. -/
theorem wd_frame {m m' : Mem} {a : Addr} {k d n : Nat} (hf : Frame [⟨a + BitVec.ofNat 64 d, n⟩] m m')
    (h : 8 * k + 8 ≤ d ∨ d + n ≤ 8 * k) (hk : 8 * k + 8 ≤ 2 ^ 63) (hd : d + n ≤ 2 ^ 63) : wd m' a k = wd m a k := by
  refine hf.readW (r := ⟨a + BitVec.ofNat 64 (8 * k), 8⟩) (Region.contains_self _ _) ?_ (by decide)
  intro r hr
  rw [List.mem_singleton.mp hr]
  exact Offset.disjoint a h (by omega_using [hk]) (by omega_using [hd])

/-! ## P on a row or column -/

/-- The pair that lane `j` of a row or column is in. -/
def half (j : Fin 16) : Fin 8 := ⟨j.val / 2, by omega_using []⟩

section
variable {a : Addr} {index : Fin 16 → Fin 128} (hi : Function.Injective index)
  {base : Fin 8 → Nat} (hbase : ∀ j : Fin 16, (index j).val = base (half j) + j.val % 2)
include hi hbase

theorem base_sep {i j : Fin 8} (h : i ≠ j) : base i + 2 ≤ base j ∨ base j + 2 ≤ base i := by
  have e : ∀ (i : Fin 8) (b : Nat) (hb : b < 2), (index ⟨2 * i.val + b, by omega_using [hb]⟩).val = base i + b := by
    intro i b hb
    rw [hbase]
    have : half ⟨2 * i.val + b, by omega_using [hb]⟩ = i := Fin.ext (by simp only [half]; omega_using [hb])
    simp only [this, show (2 * i.val + b) % 2 = b by omega_using [hb]]
  have ne : ∀ b b' (hb : b < 2) (hb' : b' < 2), base i + b ≠ base j + b' := fun b b' hb hb' he => by
    rw [← e i b hb, ← e j b' hb'] at he
    have := congrArg Fin.val (hi (Fin.ext he))
    simp only [] at this
    exact h (Fin.ext (by omega_using [this, hb, hb']))
  have n0 := ne 0 0 (by decide) (by decide)
  have n1 := ne 0 1 (by decide) (by decide)
  have n2 := ne 1 0 (by decide) (by decide)
  omega_using [n0, n1, n2]

/-- P on the pairs at `esi`, the row or column `index` of the block at `a`. -/
theorem permute_ok {p : BitVec 32} {stride : Nat} {s : State} (hesi : s.gpr .esi = p) (hm : 0 < s.mcdt)
    (hslot : ∀ i : Fin 8, addr p (i.val * stride) = a + BitVec.ofNat 64 (8 * base i))
    (hacc : ∀ i : Fin 8, InRegions s.wr (addr p (i.val * stride)) 16) :
    WP isa (.block (Impl.Argon2.X86.permute stride)) s fun t =>
      blockAt t.mem a = Spec.Argon2.permuteAt index (blockAt s.mem a) ∧ Frame [⟨a, 1024⟩] s.mem t.mem ∧
        t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.mcdt = s.mcdt := by
  have hb : ∀ i : Fin 8, base i + 2 ≤ 128 := fun i => by
    have h := hbase ⟨2 * i.val + 1, by omega_using []⟩
    have l := (index ⟨2 * i.val + 1, by omega_using []⟩).isLt
    simp only [show half ⟨2 * i.val + 1, by omega_using []⟩ = i from Fin.ext (by simp only [half]; omega_using []),
      show (2 * i.val + 1) % 2 = 1 by omega_using []] at h
    omega_using [h, l]
  let v : Vector Word 16 := gather index (blockAt s.mem a)
  let P : Pairs := ⟨fun r => (qword (s.xmm r) 0, qword (s.xmm r) 1),
    fun i => (wd s.mem (addr p (i * stride)) 0, wd s.mem (addr p (i * stride)) 1)⟩
  have z : ∀ x : Addr, x + BitVec.ofNat 64 (8 * 0) = x := fun x => BitVec.add_zero x
  have rep : Rep p stride s P s := ⟨fun r _ => (pr_qword _).symm, fun i _ => by
    have := readW_two s.mem (addr p (i * stride)) 0
    rwa [z] at this, rfl, rfl, rfl, rfl, Frame.refl _ _⟩
  have shift : ∀ (m : Mem) (i : Fin 8) (b : Nat),
      wd m (addr p (i.val * stride)) b = wd m a (base i + b) := fun m i b => by
    simp only [wd, hslot, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.mul_add]
  have word : ∀ (m : Mem) (j : Fin 16),
      (gather index (blockAt m a))[j.val] = wd m a (base (half j) + j.val % 2) := fun m j => by
    have := gather_get index (blockAt m a) j
    simp only [Fin.getElem_fin] at this
    rw [this, blockAt_get m a (index j).isLt, hbase]
  have pw : ∀ (m : Mem) (i : Fin 8), pair (gather index (blockAt m a)) i = (wd m a (base i), wd m a (base i + 1)) := by
    intro m i
    have h0 := word m ⟨2 * i.val, by omega_using []⟩
    have h1 := word m ⟨2 * i.val + 1, by omega_using []⟩
    simp only [show half ⟨2 * i.val, by omega_using []⟩ = i from Fin.ext (by simp only [half]; omega_using []),
      show 2 * i.val % 2 = 0 by omega_using [], Nat.add_zero] at h0
    simp only [show half ⟨2 * i.val + 1, by omega_using []⟩ = i from Fin.ext (by simp only [half]; omega_using []),
      show (2 * i.val + 1) % 2 = 1 by omega_using []] at h1
    exact Prod.ext h0 h1
  have sub : ∀ i : Fin 8, Region.Sub (slot p stride i.val) ⟨a, 1024⟩ := fun i => by
    rw [slot, hslot]; exact Offset.sub_base a (by have := hb i; omega_using [this])
  refine (steps_ok (p := p) hesi hm (fun i hi' j hj hij => ?_) (fun i hi' => hacc ⟨i, hi'⟩)
    Impl.Argon2.X86.permuteSteps (by decide) rep).mono fun t ht => ?_
  · have h := base_sep hi hbase (i := ⟨i, hi'⟩) (j := ⟨j, hj⟩) (fun e => hij (congrArg Fin.val e))
    have h1 := hb ⟨i, hi'⟩; have h2 := hb ⟨j, hj⟩
    rw [slot, slot, hslot ⟨i, hi'⟩, hslot ⟨j, hj⟩]
    exact Offset.disjoint a (by omega_using [h]) (by omega_using [h1]) (by omega_using [h2])
  refine ⟨eq_scatter index hi _ _ _ ?_ ?_, ht.frame.sub fun r hr => ?_, ht.gpr, ht.rd, ht.wr, ht.mcdt⟩
  · have hP : ∀ i : Fin 8, P.f i.val = pair v i := fun i => by
      rw [pw s.mem i]; exact Prod.ext (shift s.mem i 0) (shift s.mem i 1)
    have key : ∀ i : Fin 8, pair (gather index (blockAt t.mem a)) i = pair (Spec.Argon2.permute v) i := fun i => by
      rw [← permuteSteps_eq v P hP i, pw]
      have h := ht.pairs i.val i.isLt
      have r := readW_two t.mem (addr p (i.val * stride)) 0
      rw [z] at r
      rw [r] at h
      have h' := congrArg (fun x => (qword x 0, qword x 1)) h
      simp only [qword_pr_0, qword_pr_1] at h'
      rw [shift, shift] at h'
      exact h'
    apply Vector.ext
    intro j hj
    have k := key ⟨j / 2, by omega_using [hj]⟩
    simp only [pair, Prod.mk.injEq] at k
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · have e : 2 * (j / 2) = j := by omega_using [h]
      have := k.1; simp only [e] at this; exact this
    · have e : 2 * (j / 2) + 1 = j := by omega_using [h]
      have := k.2; simp only [e] at this; exact this
  · intro k hn
    simp only [Fin.getElem_fin]
    rw [blockAt_get _ _ k.isLt, blockAt_get _ _ k.isLt]
    refine ht.frame.readW (r := ⟨a + BitVec.ofNat 64 (8 * k.val), 8⟩) (Region.contains_self _ _) ?_ (by decide)
    intro r hr
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hr
    have hi' := List.mem_range.mp hi'
    have n : ∀ b (hb : b < 2), base ⟨i, hi'⟩ + b ≠ k.val := fun b hb e => by
      refine hn ⟨2 * i + b, by omega_using [hi', hb]⟩ (Fin.ext ?_)
      rw [hbase, ← e]
      simp only [show half ⟨2 * i + b, by omega_using [hb, hi']⟩ = ⟨i, hi'⟩ from
        Fin.ext (by simp only [half]; omega_using [hb]), show (2 * i + b) % 2 = b by omega_using [hb]]
    have n0 := n 0 (by decide); have n1 := n 1 (by decide); have h1 := hb ⟨i, hi'⟩
    rw [slot, hslot ⟨i, hi'⟩]
    exact Offset.disjoint a (by omega_using [n0, n1]) (by omega_using []) (by omega_using [h1])
  · obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hr
    exact ⟨_, List.mem_singleton_self _, sub ⟨i, List.mem_range.mp hi'⟩⟩

end

/-! ## Blocks as pairs of 32-bit words -/

/-- The block at `B + o`, as pairs of 32-bit words. -/
def blk (m : Mem) (B : BitVec 32) (o : Nat) : Block := Vector.ofFn fun j => rd64 m B (o + 8 * j.val)

theorem blockAt_eq {m : Mem} {B : BitVec 32} (hfit : B.toNat + 1024 ≤ 2 ^ 32) :
    blockAt m (B.setWidth 64) = blk m B 0 := by
  apply Vector.ext
  intro j hj
  simp only [blockAt, blk, Vector.getElem_ofFn, Nat.zero_add]
  rw [Proof.Blake2.X86.CompressB.rd64_eq (by omega_arith)]
  simp only [Mem.readW, BitVec.setWidth_eq]

/-! ## The contract of the proof -/

/-- `vg_argon2_compress(x, y, out, scratch)`: reads the arguments (16 bytes
above the return address) and the two input blocks, writes the output block
and 4096 bytes of scratch, and uses 12 bytes of stack. -/
def compressX86 : Contract X86.isa where
  pre s :=
    let x : Region := ⟨(arg s 0).setWidth 64, 1024⟩
    let y : Region := ⟨(arg s 1).setWidth 64, 1024⟩
    let out : Region := ⟨(arg s 2).setWidth 64, 1024⟩
    let scratch : Region := ⟨(arg s 3).setWidth 64, 4096⟩
    let args : Region := ⟨argAddr s 0, 16⟩
    let stk : Region := ⟨(s.gpr .esp - 12).setWidth 64, 16⟩
    s.rd = [x, y, args] ∧ s.wr = [out, scratch] ∧
    out.Disjoint scratch ∧ x.Disjoint out ∧ x.Disjoint scratch ∧ y.Disjoint out ∧
    y.Disjoint scratch ∧ args.Disjoint out ∧ args.Disjoint scratch ∧ stk.Disjoint out ∧
    stk.Disjoint scratch ∧
    (arg s 0).toNat + 1024 ≤ 2 ^ 32 ∧ (arg s 1).toNat + 1024 ≤ 2 ^ 32 ∧
    (arg s 2).toNat + 1024 ≤ 2 ^ 32 ∧ (arg s 3).toNat + 4096 ≤ 2 ^ 32 ∧
    12 ≤ (s.gpr .esp).toNat ∧ (s.gpr .esp).toNat + 20 ≤ 2 ^ 32
  post s s' := blockAt s'.mem ((arg s 2).setWidth 64) =
    compress (blockAt s.mem ((arg s 0).setWidth 64)) (blockAt s.mem ((arg s 1).setWidth 64))
  pub s₁ s₂ := s₁.gpr .esp = s₂.gpr .esp ∧ ∀ i < 4, arg s₁ i = arg s₂ i

section
variable (s₀ : State)

abbrev xp : BitVec 32 := arg s₀ 0
abbrev yp : BitVec 32 := arg s₀ 1
abbrev op : BitVec 32 := arg s₀ 2
abbrev scr : BitVec 32 := arg s₀ 3
abbrev esp₀ : BitVec 32 := s₀.gpr .esp
abbrev xR : Region := ⟨(xp s₀).setWidth 64, 1024⟩
abbrev yR : Region := ⟨(yp s₀).setWidth 64, 1024⟩
abbrev outR : Region := ⟨(op s₀).setWidth 64, 1024⟩
abbrev scrR : Region := ⟨(scr s₀).setWidth 64, 4096⟩
abbrev argR : Region := ⟨argAddr s₀ 0, 16⟩
/-- The 12 bytes of stack the code uses, and the return address above them. -/
abbrev stkR : Region := ⟨(esp₀ s₀ - 12).setWidth 64, 16⟩
abbrev retR : Region := ⟨(esp₀ s₀).setWidth 64, 4⟩

end

structure Pre (s₀ : State) : Prop where
  rd : s₀.rd = [xR s₀, yR s₀, argR s₀]
  wr : s₀.wr = [outR s₀, scrR s₀]
  out_scr : (outR s₀).Disjoint (scrR s₀)
  x_out : (xR s₀).Disjoint (outR s₀)
  x_scr : (xR s₀).Disjoint (scrR s₀)
  y_out : (yR s₀).Disjoint (outR s₀)
  y_scr : (yR s₀).Disjoint (scrR s₀)
  arg_out : (argR s₀).Disjoint (outR s₀)
  arg_scr : (argR s₀).Disjoint (scrR s₀)
  stk_out : (stkR s₀).Disjoint (outR s₀)
  stk_scr : (stkR s₀).Disjoint (scrR s₀)
  x_fits : (xp s₀).toNat + 1024 ≤ 2 ^ 32
  y_fits : (yp s₀).toNat + 1024 ≤ 2 ^ 32
  out_fits : (op s₀).toNat + 1024 ≤ 2 ^ 32
  scr_fits : (scr s₀).toNat + 4096 ≤ 2 ^ 32
  esp_lo : 12 ≤ (esp₀ s₀).toNat
  esp_fits : (esp₀ s₀).toNat + 20 ≤ 2 ^ 32

theorem pre_of (s₀ : State) (h : compressX86.pre s₀) : Pre s₀ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩

/-- `[(B + o) + d]` -/
theorem addr_add (B : BitVec 32) (o d : Nat) : addr (B + BitVec.ofNat 32 o) d = addr B (o + d) := by
  simp only [addr, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

namespace Pre
variable {s₀ : State} (hp : Pre s₀)
include hp

theorem scr_addr {d : Nat} (hd : d < 4096) : addr (scr s₀) d = (scr s₀).setWidth 64 + BitVec.ofNat 64 d :=
  addr_eq (by have := hp.scr_fits; omega_using [this, hd])

theorem x_addr {d : Nat} (hd : d < 1024) : addr (xp s₀) d = (xp s₀).setWidth 64 + BitVec.ofNat 64 d :=
  addr_eq (by have := hp.x_fits; omega_using [this, hd])

theorem y_addr {d : Nat} (hd : d < 1024) : addr (yp s₀) d = (yp s₀).setWidth 64 + BitVec.ofNat 64 d :=
  addr_eq (by have := hp.y_fits; omega_using [this, hd])

theorem out_addr {d : Nat} (hd : d < 1024) : addr (op s₀) d = (op s₀).setWidth 64 + BitVec.ofNat 64 d :=
  addr_eq (by have := hp.out_fits; omega_using [this, hd])

theorem scr_contains {d n : Nat} (hn : 0 < n) (hd : d + n ≤ 4096) : (scrR s₀).Contains (addr (scr s₀) d) n := by
  rw [hp.scr_addr (by omega_using [hn, hd])]; exact Offset.contains_base _ hd (by omega_using [hd])

theorem out_contains {d n : Nat} (hn : 0 < n) (hd : d + n ≤ 1024) : (outR s₀).Contains (addr (op s₀) d) n := by
  rw [hp.out_addr (by omega_using [hn, hd])]; exact Offset.contains_base _ hd (by omega_using [hd])

theorem scr_in {s : State} (hw : s.wr = s₀.wr) {d n : Nat} (hn : 0 < n) (hd : d + n ≤ 4096) :
    InRegions s.wr (addr (scr s₀) d) n :=
  ⟨scrR s₀, by simp [hw, hp.wr], hp.scr_contains hn hd⟩

theorem out_in {s : State} (hw : s.wr = s₀.wr) {d n : Nat} (hn : 0 < n) (hd : d + n ≤ 1024) :
    InRegions s.wr (addr (op s₀) d) n :=
  ⟨outR s₀, by simp [hw, hp.wr], hp.out_contains hn hd⟩

theorem x_in {s : State} (hr : s.rd = s₀.rd) {d n : Nat} (hn : 0 < n) (hd : d + n ≤ 1024) :
    InRegions (s.rd ++ s.wr) (addr (xp s₀) d) n :=
  ⟨xR s₀, by simp [hr, hp.rd], by
    rw [hp.x_addr (by omega_using [hn, hd])]; exact Offset.contains_base _ hd (by omega_using [hd])⟩

theorem y_in {s : State} (hr : s.rd = s₀.rd) {d n : Nat} (hn : 0 < n) (hd : d + n ≤ 1024) :
    InRegions (s.rd ++ s.wr) (addr (yp s₀) d) n :=
  ⟨yR s₀, by simp [hr, hp.rd], by
    rw [hp.y_addr (by omega_using [hn, hd])]; exact Offset.contains_base _ hd (by omega_using [hd])⟩

theorem arg_contains {d : Nat} (hd : 4 ≤ d) (hd' : d + 4 ≤ 20) :
    (argR s₀).Contains (addr (esp₀ s₀) d) 4 := by
  have := hp.esp_fits
  show (⟨addr (esp₀ s₀) 4, 16⟩ : Region).Contains _ _
  rw [addr_eq (by omega_using [this]), addr_eq (by omega_using [this, hd'])]
  exact Offset.contains _ hd (by omega_using [hd']) (by omega_using [])

theorem arg_in {s : State} (hr : s.rd = s₀.rd) {d : Nat} (hd : 4 ≤ d) (hd' : d + 4 ≤ 20) :
    InRegions (s.rd ++ s.wr) (addr (esp₀ s₀) d) 4 :=
  ⟨argR s₀, by simp [hr, hp.rd], hp.arg_contains hd hd'⟩

/-- The arguments and the 12 bytes below the return address are apart. -/
theorem arg_stk : (argR s₀).Disjoint ⟨(esp₀ s₀ - 12).setWidth 64, 12⟩ := by
  have h1 := hp.esp_fits; have h2 := hp.esp_lo
  refine (Offset.disjoint_of_le (r₁ := ⟨(esp₀ s₀ - 12).setWidth 64, 12⟩) ?_ ?_).symm
  · show ((esp₀ s₀ - 12).setWidth 64).toNat + 12 ≤ (addr (esp₀ s₀) 4).toNat
    rw [addr_eq (by omega_using [h1])]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat,
      show (12 : BitVec 32).toNat = 12 from rfl]
    omega_arith
  · show (addr (esp₀ s₀) 4).toNat + 16 ≤ 2 ^ 64
    have := BitVec.isLt (esp₀ s₀ + BitVec.ofNat 32 4)
    simp only [addr, BitVec.toNat_setWidth]
    omega_arith

theorem ret_sub : Region.Sub (retR s₀) (stkR s₀) := by
  have h1 := hp.esp_fits; have h2 := hp.esp_lo
  have e : (esp₀ s₀).setWidth 64 = (esp₀ s₀ - 12).setWidth 64 + BitVec.ofNat 64 12 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat,
      show (12 : BitVec 32).toNat = 12 from rfl]
    omega_arith
  show Region.Sub ⟨(esp₀ s₀).setWidth 64, 4⟩ _
  rw [e]; exact Offset.sub_base _ (by decide)

omit hp in
theorem frame_sub : Region.Sub ⟨(esp₀ s₀ - 12).setWidth 64, 12⟩ (stkR s₀) := Region.sub_prefix (by decide)

/-- An argument is unchanged while only `out`, `scratch` and the stack are written. -/
theorem arg_frame {m : Mem} (hf : Frame [outR s₀, scrR s₀, ⟨(esp₀ s₀ - 12).setWidth 64, 12⟩] s₀.mem m) {d : Nat}
    (hd : 4 ≤ d) (hd' : d + 4 ≤ 20) :
    m.readW (addr (esp₀ s₀) d) 32 = s₀.mem.readW (addr (esp₀ s₀) d) 32 := by
  refine hf.readW (r := argR s₀) (hp.arg_contains hd hd') ?_ (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hp.arg_out, hp.arg_scr, hp.arg_stk⟩

end Pre

end VG.Proof.Argon2.X86
