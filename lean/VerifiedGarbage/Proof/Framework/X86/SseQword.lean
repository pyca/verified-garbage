module
public import VerifiedGarbage.Proof.Framework.X86.Exec
public import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86.SseDword
import VerifiedGarbage.Proof.Framework.X86.Sse
import VerifiedGarbage.Proof.Framework.X86.SseRegUpd
import VerifiedGarbage.Proof.Framework.X86.Reduce
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Framework.X86.Wp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PlainSimp

/-!
# Two 64-bit words in an XMM register (32-bit x86)

`pr w` is the register that holds the two words `w`. What the SSE2
instructions compute on it, the rotations that BLAKE2b's `G` and Argon2's GB
make of them, and pairs of words in memory.
-/

@[expose] public section
namespace VG.X86.Qwords
open VG VG.X86

/-- Two words: those of a register, the low one first. -/
abbrev Two := BitVec 64 × BitVec 64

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

theorem swap32 (x : BitVec 64) : x.extractLsb' 0 32 ++ x.extractLsb' 32 32 = x.rotateRight 32 := by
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

theorem halves (x : BitVec 64) : x.extractLsb' 32 32 ++ x.extractLsb' 0 32 = x := by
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

theorem rot16 (x : BitVec 64) {k r : Nat} (hk : k < 4) (hr : r < 16) :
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

theorem rotr24 (x : BitVec 64) : x >>> 24 ^^^ x <<< 40 = x.rotateRight 24 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_rotateRight,
    Nat.reduceMod, Nat.reduceSub, hi, decide_true, Bool.true_and]
  by_cases h : i < 40
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge x (24 + i) (by omega_using [h])]

theorem rotr63 (x : BitVec 64) : x >>> 63 ^^^ (x + x) = x.rotateRight 63 := by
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

/-! ## Rotations -/

theorem mcdt_setXmm (s : State) (r : XReg) (v : BitVec 128) : (s.setXmm r v).mcdt = s.mcdt := rfl

/-- The state is `s` but for the XMM registers. -/
structure XOnly (s t : State) : Prop where
  gpr : t.gpr = s.gpr
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  mcdt : t.mcdt = s.mcdt
  zf : t.zf = s.zf

theorem XOnly.trans {s t u : State} (h : XOnly s t) (h' : XOnly t u) : XOnly s u :=
  ⟨h'.gpr.trans h.gpr, h'.mem.trans h.mem, h'.rd.trans h.rd, h'.wr.trans h.wr, h'.mcdt.trans h.mcdt, h'.zf.trans h.zf⟩

/-- `t` is `s` but for the XMM register `d`, which holds `v`, and temporaries. -/
structure Sets (s t : State) (d : XReg) (v : Two) : Prop where
  set : t.xmm d = pr v
  other : ∀ r, r ≠ d → r ≠ .xmm4 → r ≠ .xmm5 → t.xmm r = s.xmm r
  only : XOnly s t

/-- `d := (d ^ a) >>> 32`, a shuffle. -/
theorem rot32_ok {d a : XReg} {s : State} {D A : Two} (hD : s.xmm d = pr D) (hA : s.xmm a = pr A) :
    WP isa (.block [.xop (.bin .pxor d a), .xop (.pshufd d d 0xb1)]) s fun t =>
      Sets s t d ((D.1 ^^^ A.1).rotateRight 32, (D.2 ^^^ A.2).rotateRight 32) := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, reduceExec, XOp.exec, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r h1 _ _ => ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp only [RegUpd.xmm_setXmm_self, hA, hD, pr_pxor, pr_pshufd_b1]
  · simp only [RegUpd.xmm_setXmm_of_ne, h1, not_false_eq_true]

/-- `d := (d ^ a) >>> 16`, a shuffle. -/
theorem rot16_ok {d a : XReg} {s : State} {D A : Two} (hD : s.xmm d = pr D) (hA : s.xmm a = pr A) :
    WP isa (.block [.xop (.bin .pxor d a), .xop (.pshuflw d d 0x39), .xop (.pshufhw d d 0x39)]) s fun t =>
      Sets s t d ((D.1 ^^^ A.1).rotateRight 16, (D.2 ^^^ A.2).rotateRight 16) := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, reduceExec, XOp.exec, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r h1 _ _ => ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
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
  refine ⟨?_, fun r h1 _ h5' => ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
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
  refine ⟨?_, fun r h1 _ h5' => ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp only [RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne, not_false_eq_true, hd5, h5, eval_movdqa, hA, hD, pr_pxor,
      pr_paddq, pr_psrlq _ (show (BitVec.ofNat 8 63).toNat = 63 from rfl) (by decide), rotr63]
  · simp only [RegUpd.xmm_setXmm_of_ne, h1, h5', not_false_eq_true]

/-! ## Words in memory -/

/-- BitVec 64 `k` of the block at `a`. -/
def wd (m : Mem) (a : Addr) (k : Nat) : BitVec 64 := m.readW (a + BitVec.ofNat 64 (8 * k)) 64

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

end VG.X86.Qwords
