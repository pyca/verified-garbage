module

public import VerifiedGarbage.Proof.SlhDsa.AArch64.VerifyXmssLanes
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on AArch64, `xmssPk`: the table of the chains

`permTable` (`Impl/SlhDsa/AArch64/Verify.lean`) writes the chains `c < len`
in the order of their digits, those of digit 0 first, each digit's in
order (`sortedBelow len dg 16`, `Proof/SlhDsa/ChainOrder.lean`), a byte
each, from `oPerm`: for each digit `d` (`x14`) and chain `c` (`x10`), it
stores `c` at the next place (`x12`), which moves on if `c`'s digit is `d`
(`permTable_ok`). It writes only its registers and the table's frame, so
`XK0` holds throughout, and with the table, `XK`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.XmssPk

open VG VG.AArch64
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.AArch64 (Layout)
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Proof.SlhDsa.AArch64.TreeBase (Up Mu in_scr in_scr' wp_addi wp_subi wp_addr wp_lsr wp_movz wp_eor wp_ldrb
  wp_strb)

variable {p : Params}

/-- `((a ^ b) - 1) >> 63`: whether `a = b`. -/
theorem eqbit {a b : Nat} (ha : a < 16) (hb : b < 16) :
    ((BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b) - BitVec.ofNat 64 1) >>> 63 =
      BitVec.ofNat 64 (if a = b then 1 else 0) := by
  have hx : (BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b).toNat = a ^^^ b := by
    rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hlt : a ^^^ b < 2 ^ 4 := Nat.xor_lt_two_pow (by omega) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, hx, Nat.shiftRight_eq_div_pow]
  by_cases h : a = b
  · subst h
    simp
  · have hne : a ^^^ b ≠ 0 := fun e => h (Nat.eq_of_testBit_eq fun i => by
      have := congrArg (Nat.testBit · i) e
      simp only [Nat.testBit_xor, Nat.zero_testBit] at this
      revert this; cases a.testBit i <;> cases b.testBit i <;> simp)
    rw [ite_eq_right h]
    simp only [BitVec.toNat_ofNat]
    omega

/-- `a - b` is nonzero iff `a ≠ b`. -/
theorem sub_bne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b != 0) = decide (a ≠ b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0 := fun e => by
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
        show (0 : BitVec 64).toNat = 0 from rfl] at this
      omega
    rw [show (BitVec.ofNat 64 a - BitVec.ofNat 64 b != 0) = true from bne_iff_ne.mpr this]
    exact (decide_eq_true h).symm

theorem upKeep {s s' : State} {d : Reg} {x : BitVec 64} (h : Up s s' d x) : Keep [d] s s' :=
  (upOnly h).keep

theorem muKeep {s s' : State} {m : Mem} (h : Mu s s' m) : Keep [] s s' :=
  ⟨fun r _ => by rw [h.gpr], h.rd, h.wr, h.sp, fun r _ => by rw [h.v]⟩

/-- What every state of `permTable` holds. -/
def PB (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat) (t : State) : Prop :=
  XK0 p σ S sig pk a D t ∧ t.gpr .x22 = BitVec.ofNat 64 0

/-- The digits as a function. -/
abbrev dgOf (D : List Nat) (c : Nat) : Nat := D.getD c 0

/-- The inner loop's invariant, at the measure `m = len - c`. -/
def II (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat) (d m : Nat) (t : State) : Prop :=
  ∃ c, m = p.len - c ∧ c < p.len ∧ PB p σ S sig pk a D t ∧ t.gpr .x14 = BitVec.ofNat 64 d ∧
    t.gpr .x10 = BitVec.ofNat 64 c ∧ t.gpr .x12 = BitVec.ofNat 64 (lst p.len (dgOf D) d c).length ∧
    PermOk t.mem S (lst p.len (dgOf D) d c)

/-- After the chains of digit `d`. -/
def IX (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat) (d : Nat) (t : State) : Prop :=
  PB p σ S sig pk a D t ∧ t.gpr .x14 = BitVec.ofNat 64 d ∧
    t.gpr .x12 = BitVec.ofNat 64 (sortedBelow p.len (dgOf D) (d + 1)).length ∧
    PermOk t.mem S (sortedBelow p.len (dgOf D) (d + 1))

/-- Whether the chains go on after the one at the measure `m`. -/
def icont (p : Params) (m : Nat) : Bool := decide (p.len - m + 1 ≠ p.len)

section
variable {σ : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}

/-- The byte just written. -/
theorem write1_self (m : Mem) (x : Addr) (c : Nat) :
    m.write x 1 ((BitVec.ofNat 64 c).setWidth 8) x = BitVec.ofNat 8 c := by
  simp only [Mem.write, BitVec.sub_self, BitVec.toNat_zero, Nat.lt_one_iff, ↓reduceIte, Nat.mul_zero]
  apply BitVec.eq_of_toNat_eq
  simp

/-- One chain of the inner loop. -/
theorem istep (hz : Sz p) (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) {d : Nat} (hd : d < 16)
    (hD : ∀ c < p.len, D.getD c 0 < 16) (m : Nat) (t : State) (h : II p σ S sig pk a D d m t) :
    WP isa (.block (Impl.SlhDsa.AArch64.Verify.permStep p)) t fun t' =>
      isa.eval (.nonzero .x .x9) t' = some (icont p m) ∧
      (icont p m = false → IX p σ S sig pk a D d t') ∧
      (icont p m = true → m - 1 < m ∧ II p σ S sig pk a D d (m - 1) t') := by
  obtain ⟨c, rfl, hc, ⟨hx, h22⟩, h14, h10, h12, hP⟩ := h
  have hl := hz.len
  have hn32 := hz.n32
  have hpos : (lst p.len (dgOf D) d c).length ≤ p.len := lst_len_le (by omega)
  have hw : (⟨S, 65536⟩ : Region) ∈ t.wr := by rw [hx.wr]; exact TreeBase.regions_scr hR
  have eD : Layout.oDigits = 1856 := rfl
  have eP : Impl.SlhDsa.AArch64.Verify.oPerm = 1280 := rfl
  simp only [Impl.SlhDsa.AArch64.Verify.permStep]
  refine wp_addr fun t₁ u₁ => wp_ldrb (a := at' S (Layout.oDigits + c)) (by decide)
    (by rw [u₁.gpr, hx.x19, h10, addr_add, Nat.add_comm])
    (by rw [u₁.rd, u₁.wr]; exact in_scr' hw (by rw [eD]; omega)) fun t₂ u₂ => wp_eor fun t₃ u₃ =>
    wp_subi (by decide) fun t₄ u₄ => wp_lsr (by decide) fun t₅ u₅ => wp_addr fun t₆ u₆ => ?_
  have g19 : t₆.gpr .x19 = S := by
    rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), hx.x19]
  have g12 : t₅.gpr .x12 = BitVec.ofNat 64 (lst p.len (dgOf D) d c).length := by
    rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), h12]
  have g10 : t₆.gpr .x10 = BitVec.ofNat 64 c := by
    rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), h10]
  have hdc : digitAt t.mem S c = D.getD c 0 := hx.dig c hc
  have g11 : t₅.gpr .x11 = BitVec.ofNat 64 (if dgOf D c = d then 1 else 0) := by
    rw [u₅.gpr, u₄.gpr, u₃.gpr, u₂.gpr, u₂.other _ (by decide), u₁.other _ (by decide),
      h14, u₁.mem, digit_byte, hdc]
    exact eqbit (hD c hc) hd
  have m₆ : t₆.mem = t.mem := by rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have w₆ : t₆.wr = t.wr := by rw [u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]
  have pa : at' S (Impl.SlhDsa.AArch64.Verify.oPerm + (lst p.len (dgOf D) d c).length) =
      t₆.gpr .x13 + BitVec.ofNat 64 Impl.SlhDsa.AArch64.Verify.oPerm := by
    rw [u₆.gpr, g12, u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), hx.x19, addr_add, Nat.add_comm]
  refine wp_strb (a := at' S (Impl.SlhDsa.AArch64.Verify.oPerm + (lst p.len (dgOf D) d c).length)) (by decide)
    pa.symm (by rw [w₆]; exact in_scr hw (by rw [eP]; omega)) fun t₇ u₇ => wp_addr fun t₈ u₈ =>
    wp_addi (by decide) fun t₉ u₉ => wp_subi (by omega) fun t₁₀ u₁₀ => WP.block_nil ?_
  -- the values
  have hm₇ : t₇.mem = t.mem.write (at' S (Impl.SlhDsa.AArch64.Verify.oPerm + (lst p.len (dgOf D) d c).length)) 1
      ((BitVec.ofNat 64 c).setWidth 8) := by rw [u₇.mem, g10, m₆]
  have g12' : t₁₀.gpr .x12 = BitVec.ofNat 64 (lst p.len (dgOf D) d (c + 1)).length := by
    rw [u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.gpr, u₇.gpr, u₆.other _ (by decide),
      u₆.other _ (by decide), g12, g11, lst_succ, List.length_append]
    by_cases h : dgOf D c = d
    · rw [ite_eq_left h, ite_eq_left h, List.length_singleton, BitVec.ofNat_add]
    · rw [ite_eq_right h, ite_eq_right h, List.length_nil, Nat.add_zero]; exact BitVec.add_zero _
  have g10' : t₁₀.gpr .x10 = BitVec.ofNat 64 (c + 1) := by
    rw [u₁₀.other _ (by decide), u₉.gpr, u₈.other _ (by decide), u₇.gpr, g10, BitVec.ofNat_add]
  have g9 : t₁₀.gpr .x9 = BitVec.ofNat 64 (c + 1) - BitVec.ofNat 64 p.len := by
    rw [u₁₀.gpr, u₉.gpr, u₈.other _ (by decide), u₇.gpr, g10, BitVec.ofNat_add]
  have g14 : t₁₀.gpr .x14 = BitVec.ofNat 64 d := by
    rw [u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide), u₇.gpr, u₆.other _ (by decide),
      u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), h14]
  have F₇ : Frame [⟨at' S (Impl.SlhDsa.AArch64.Verify.oPerm + (lst p.len (dgOf D) d c).length), 1⟩] t.mem t₇.mem := by
    rw [hm₇]
    exact (Frame.refl _ _).write (List.mem_singleton_self _) _ (by simp [Region.Contains])
  have K₁₀ : Keep [.x11, .x11, .x11, .x11, .x11, .x13, .x12, .x10, .x9] t t₁₀ :=
    (((((((upKeep u₁).trans (upKeep u₂)).trans (upKeep u₃)).trans (upKeep u₄)).trans (upKeep u₅)).trans
      (upKeep u₆)).trans ((muKeep u₇).trans (upKeep u₈))).trans ((upKeep u₉).trans (upKeep u₁₀)) |>.mono (by simp)
  have m₁₀ : t₁₀.mem = t₇.mem := by rw [u₁₀.mem, u₉.mem, u₈.mem]
  have X₁₀ : XK0 p σ S sig pk a D t₁₀ := XK0.stepS' hz hx (by decide) K₁₀ (by rw [m₁₀]; exact F₇) fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact .inl ⟨_, _, rfl, .inr ⟨by omega, by rw [eP]; omega⟩⟩
  have hb₁₀ : PB p σ S sig pk a D t₁₀ := ⟨X₁₀, by rw [K₁₀.gpr _ (by decide), h22]⟩
  have hP₁₀ : PermOk t₁₀.mem S (lst p.len (dgOf D) d (c + 1)) := by
    intro i hi
    rw [m₁₀]
    have hl' := lst_succ p.len (dgOf D) d c
    by_cases hil : i < (lst p.len (dgOf D) d c).length
    · rw [F₇ _ fun r hr hc => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint S (d := Impl.SlhDsa.AArch64.Verify.oPerm + i) (n := 1)
          (e := Impl.SlhDsa.AArch64.Verify.oPerm + (lst p.len (dgOf D) d c).length) (k := 1) (by omega)
          (by rw [eP]; omega) (by rw [eP]; omega) _ (by simp [Region.Contains]) hc, hP i hil]
      simp only [hl', List.getElem_append_left hil]
    · have hi' : i < (lst p.len (dgOf D) d c ++ (if dgOf D c = d then [c] else [])).length := by rw [← hl']; exact hi
      rw [List.length_append] at hi'
      by_cases h : dgOf D c = d
      · simp only [h, ↓reduceIte, List.length_singleton] at hi'
        have e : i = (lst p.len (dgOf D) d c).length := by omega
        subst e
        rw [hm₇, write1_self]
        simp only [hl', h, ↓reduceIte, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_cons_zero]
      · simp only [h, ↓reduceIte, List.length_nil] at hi'; omega
  have hcont : icont p (p.len - c) = decide (c + 1 ≠ p.len) := by
    simp only [icont, show p.len - (p.len - c) = c by omega]
  refine ⟨(MlKem.AArch64.eval_nonzero _ _).trans (by rw [g9, sub_bne (by omega) (by omega), hcont]),
    fun hf => ?_, fun ht => ?_⟩
  · rw [hcont] at hf
    have e : c + 1 = p.len := by simpa using hf
    have el : lst p.len (dgOf D) d (c + 1) = sortedBelow p.len (dgOf D) (d + 1) := by
      rw [e, lst, sortedBelow_succ, chainsOf]
    rw [el] at g12' hP₁₀
    exact ⟨hb₁₀, g14, g12', hP₁₀⟩
  · rw [hcont] at ht
    have e : c + 1 ≠ p.len := by simpa using ht
    exact ⟨by omega, c + 1, by omega, by omega, hb₁₀, g14, g10', g12', hP₁₀⟩

/-- The outer loop's invariant, at the measure `m = 16 - d`. -/
def OI (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat) (m : Nat) (t : State) : Prop :=
  ∃ d, m = 16 - d ∧ d < 16 ∧ PB p σ S sig pk a D t ∧ t.gpr .x14 = BitVec.ofNat 64 d ∧
    t.gpr .x12 = BitVec.ofNat 64 (sortedBelow p.len (dgOf D) d).length ∧ PermOk t.mem S (sortedBelow p.len (dgOf D) d)

/-- Whether the digits go on after the one at the measure `m`. -/
def ocont (m : Nat) : Bool := decide (16 - m + 1 ≠ 16)

/-- `PB` past a block that writes registers of the table's loops only. -/
theorem PB.regs (hz : Sz p) {t t' : State} (h : PB p σ S sig pk a D t) {R : List Reg}
    (hR : ∀ r ∈ [Reg.x19, .x20, .x21, .x22, .x27, .x28], r ∉ R) (hk : Keep R t t') (hm : t'.mem = t.mem) :
    PB p σ S sig pk a D t' :=
  ⟨XK0.stepS' hz h.1 (fun r hr => hR r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with h | h | h | h | h <;> simp [h])) hk (W := []) (by rw [hm]; exact Frame.refl _ _)
      (fun r hr => absurd hr List.not_mem_nil),
    by rw [hk.gpr _ (hR _ (by simp)), h.2]⟩

/-- The block before the inner loop: chain 0. -/
theorem ipre (hz : Sz p) {d : Nat} {t : State} (h : OI p σ S sig pk a D (16 - d) t) (hd : d < 16) :
    WP isa (.block [.movz .x .x10 0 0]) t (II p σ S sig pk a D d (p.len - 0)) := by
  obtain ⟨d', e, _, hb, h14, h12, hP⟩ := h
  obtain rfl : d' = d := by omega
  have hl := hz.len
  refine wp_movz fun t₁ u₁ => WP.block_nil ?_
  have el : lst p.len (dgOf D) d' 0 = sortedBelow p.len (dgOf D) d' := by simp [lst]
  refine ⟨0, rfl, by omega, hb.regs hz (by decide) (upKeep u₁) u₁.mem, by rw [u₁.other _ (by decide), h14],
    by rw [u₁.gpr]; rfl, by rw [u₁.other _ (by decide), h12, el], by rw [u₁.mem, el]; exact hP⟩

/-- The block after the inner loop: `d + 1`. -/
theorem ipost (hz : Sz p) {d : Nat} {t : State} (hd : d < 16) (h : IX p σ S sig pk a D d t) :
    WP isa (.block [.addImm .x .x14 .x14 1, .subImm .x .x9 .x14 16]) t fun t' =>
      isa.eval (.nonzero .x .x9) t' = some (ocont (16 - d)) ∧ (ocont (16 - d) = false → PB p σ S sig pk a D t' ∧
        PermOk t'.mem S (sortedBelow p.len (dgOf D) 16)) ∧ (ocont (16 - d) = true → 16 - d - 1 < 16 - d ∧
        OI p σ S sig pk a D (16 - d - 1) t') := by
  obtain ⟨hb, h14, h12, hP⟩ := h
  refine wp_addi (by decide) fun s₁ u₁ => wp_subi (by decide) fun s₂ u₂ => WP.block_nil ?_
  have g14 : s₂.gpr .x14 = BitVec.ofNat 64 (d + 1) := by rw [u₂.other _ (by decide), u₁.gpr, h14, BitVec.ofNat_add]
  have g9 : s₂.gpr .x9 = BitVec.ofNat 64 (d + 1) - BitVec.ofNat 64 16 := by rw [u₂.gpr, u₁.gpr, h14, BitVec.ofNat_add]
  have hb₂ : PB p σ S sig pk a D s₂ := hb.regs hz (by decide) ((upKeep u₁).trans (upKeep u₂)) (by rw [u₂.mem, u₁.mem])
  have hm₂ : s₂.mem = t.mem := by rw [u₂.mem, u₁.mem]
  have hcont : ocont (16 - d) = decide (d + 1 ≠ 16) := by simp only [ocont, show 16 - (16 - d) = d by omega]
  refine ⟨(MlKem.AArch64.eval_nonzero _ _).trans (by rw [g9, sub_bne (by omega) (by omega), hcont]),
    fun hf => ?_, fun ht => ?_⟩
  · rw [hcont] at hf
    have e : d + 1 = 16 := by simpa using hf
    rw [e] at hP
    exact ⟨hb₂, by rw [hm₂]; exact hP⟩
  · rw [hcont] at ht
    have e : d + 1 ≠ 16 := by simpa using ht
    refine ⟨by omega, d + 1, by omega, by omega, hb₂, g14, ?_, by rw [hm₂]; exact hP⟩
    rw [u₂.other _ (by decide), u₁.other _ (by decide), h12]

/-- One digit of the outer loop. -/
theorem ostep (hz : Sz p) (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) (hD : ∀ c < p.len, D.getD c 0 < 16)
    (m : Nat) (t : State) (h : OI p σ S sig pk a D m t) :
    WP isa (Impl.SlhDsa.AArch64.Verify.permDigit p) t fun t' => isa.eval (.nonzero .x .x9) t' = some (ocont m) ∧
      (ocont m = false → PB p σ S sig pk a D t' ∧ PermOk t'.mem S (sortedBelow p.len (dgOf D) 16)) ∧
      (ocont m = true → m - 1 < m ∧ OI p σ S sig pk a D (m - 1) t') := by
  obtain ⟨d, rfl, hd, _⟩ := id h
  unfold Impl.SlhDsa.AArch64.Verify.permDigit
  refine WP.seq (ipre hz h hd |>.mono fun t₁ h₁ => ?_)
  refine WP.seq (TreeBase.wpLoop (icont p) (fun m => m - 1) (istep hz hR hd hD) _ h₁ |>.mono fun t₂ h₂ => ?_)
  exact ipost hz hd h₂

/-- The block before the outer loop: digit 0, place 0. -/
theorem perm_init (hz : Sz p) {s : State} (hx : XK0 p σ S sig pk a D s) (h22 : s.gpr .x22 = BitVec.ofNat 64 0) :
    WP isa (.block [.movz .x .x14 0 0, .movz .x .x12 0 0]) s (OI p σ S sig pk a D (16 - 0)) := by
  refine wp_movz fun s₁ u₁ => wp_movz fun s₂ u₂ => WP.block_nil ?_
  have hb : PB p σ S sig pk a D s₂ := PB.regs hz ⟨hx, h22⟩ (by decide) ((upKeep u₁).trans (upKeep u₂))
    (by rw [u₂.mem, u₁.mem])
  exact ⟨0, rfl, by omega, hb, by rw [u₂.other _ (by decide), u₁.gpr]; rfl, by rw [u₂.gpr]; simp [sortedBelow],
    fun i hi => by simp [sortedBelow] at hi⟩

/-- The table (`permTable`): the chains in the order of their digits `D`,
every chain once; and `XK`. -/
theorem permTable_ok (hz : Sz p) (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) {s : State}
    (hx : XK0 p σ S sig pk a D s) (h22 : s.gpr .x22 = BitVec.ofNat 64 0) (hD : ∀ c < p.len, D.getD c 0 < 16)
    {Q : State → Prop} (k : ∀ t, XK p σ S sig pk a D t → t.gpr .x22 = BitVec.ofNat 64 0 → Q t) :
    WP isa (Impl.SlhDsa.AArch64.Verify.permTable p) s Q := by
  unfold Impl.SlhDsa.AArch64.Verify.permTable
  refine WP.seq (WP.mono (perm_init hz hx h22) fun s₂ h₀ => ?_)
  exact TreeBase.wpLoop ocont (fun m => m - 1) (ostep hz hR hD) _ h₀ |>.mono fun t ⟨hb, hP⟩ =>
    k t ⟨hb.1, hP, hD⟩ hb.2

end

end VG.Proof.SlhDsa.AArch64.XmssPk
