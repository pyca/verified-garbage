module

-- separate module: the table of the chains, a stage of `xmssPk`'s proof rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyPkChain
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsCT

/-!
# SLH-DSA on x86-64, `xmssPk`: the table of the chains

`permTable` (`Impl/SlhDsa/X86_64/Verify.lean`) writes the chains `c < len`
in the order of their digits, those of digit 0 first, each digit's in
order (`sortedBelow len dg 16`), a byte each, from `oPerm`: for each digit
`d` (`rcx`) and chain `c` (`rdx`), it stores `c` at the next place (`rsi`),
which moves on if `c`'s digit is `d`. The table holds every chain once
(`sorted_perm`), so that the groups of `xmssPk` that take their chains from
it compute every chain.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64

open VG VG.X86_64
open VG.Impl.SlhDsa.X86_64 (Layout)
open VG.Spec.SlhDsa
open VG.Proof.Sha3.X86_64 (Upd wp_mov32i wp_addi wp_subi wp_movzx8 wp_store8)
open VG.Proof.SlhDsa.X86_64.Levels (wp_add in_scr in_scr')

/-! ## The order -/

/-- The chains `c < len` whose digit `dg c` is `d`, in order. -/
def chainsOf (len : Nat) (dg : Nat → Nat) (d : Nat) : List Nat := (List.range len).filter fun c => dg c = d

/-- The chains whose digit is below `d`, in the order of their digits. -/
def sortedBelow (len : Nat) (dg : Nat → Nat) (d : Nat) : List Nat := (List.range d).flatMap (chainsOf len dg)

theorem sortedBelow_succ (len : Nat) (dg : Nat → Nat) (d : Nat) :
    sortedBelow len dg (d + 1) = sortedBelow len dg d ++ chainsOf len dg d := by
  simp [sortedBelow, List.range_succ, List.flatMap_append]

theorem sortedBelow_perm (len : Nat) (dg : Nat → Nat) : ∀ d,
    (sortedBelow len dg d ++ (List.range len).filter fun c => d ≤ dg c).Perm (List.range len)
  | 0 => by
    simp only [sortedBelow, List.range_zero, List.flatMap_nil, List.nil_append, Nat.zero_le, decide_true]
    rw [List.filter_eq_self.mpr fun _ _ => rfl]
  | d + 1 => by
    refine List.Perm.trans ?_ (sortedBelow_perm len dg d)
    rw [sortedBelow_succ, List.append_assoc]
    refine List.Perm.append_left _ ?_
    have h := List.filter_append_perm (fun c => decide (dg c = d)) ((List.range len).filter fun c => d ≤ dg c)
    refine List.Perm.trans ?_ h
    rw [chainsOf, List.filter_filter, List.filter_filter]
    have e1 : ((List.range len).filter fun c => decide (dg c = d)) =
        (List.range len).filter fun c => decide (dg c = d) && decide (d ≤ dg c) :=
      List.filter_congr fun c _ => by by_cases h : dg c = d <;> simp [h]
    have e2 : ((List.range len).filter fun c => decide (d + 1 ≤ dg c)) =
        (List.range len).filter fun c => !decide (dg c = d) && decide (d ≤ dg c) :=
      List.filter_congr fun c _ => by by_cases h : dg c = d <;> simp [h] <;> omega
    rw [e1, e2]

/-- With every digit at most 15, the order holds every chain once. -/
theorem sorted_perm {len : Nat} {dg : Nat → Nat} (hD : ∀ c < len, dg c ≤ 15) :
    (sortedBelow len dg 16).Perm (List.range len) := by
  have h := sortedBelow_perm len dg 16
  have e : ((List.range len).filter fun c => 16 ≤ dg c) = [] :=
    List.filter_eq_nil_iff.mpr fun c hc => by have := hD c (List.mem_range.mp hc); simp; omega
  rwa [e, List.append_nil] at h

theorem sorted_length {len : Nat} {dg : Nat → Nat} (hD : ∀ c < len, dg c ≤ 15) :
    (sortedBelow len dg 16).length = len := by
  rw [(sorted_perm hD).length_eq, List.length_range]

theorem sorted_lt {len : Nat} {dg : Nat → Nat} (d : Nat) {x : Nat} (h : x ∈ sortedBelow len dg d) : x < len := by
  simp only [sortedBelow, chainsOf, List.mem_flatMap, List.mem_filter, List.mem_range] at h
  obtain ⟨_, _, h, _⟩ := h; exact h

theorem sorted_surj {len : Nat} {dg : Nat → Nat} (hD : ∀ c < len, dg c ≤ 15) {c : Nat} (hc : c < len) :
    ∃ i, ∃ h : i < len, (sortedBelow len dg 16)[i]'(by rw [sorted_length hD]; exact h) = c := by
  have hm : c ∈ sortedBelow len dg 16 := (sorted_perm hD).mem_iff.mpr (List.mem_range.mpr hc)
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hm
  exact ⟨i, by rw [sorted_length hD] at hi; exact hi, e⟩

/-- The table after the chains below `c` of digit `d`. -/
def lst (len : Nat) (dg : Nat → Nat) (d c : Nat) : List Nat :=
  sortedBelow len dg d ++ (List.range c).filter fun c' => dg c' = d

theorem lst_succ (len : Nat) (dg : Nat → Nat) (d c : Nat) :
    lst len dg d (c + 1) = lst len dg d c ++ (if dg c = d then [c] else []) := by
  simp only [lst, List.range_succ, List.filter_append, List.append_assoc]
  by_cases h : dg c = d <;> simp [h]

theorem lst_len_le {len : Nat} {dg : Nat → Nat} {d c : Nat} (hc : c ≤ len) : (lst len dg d c).length ≤ len := by
  have h := (sortedBelow_perm len dg d).length_eq
  rw [List.length_append, List.length_range] at h
  rw [lst, List.length_append]
  have : ((List.range c).filter fun c' => decide (dg c' = d)).length ≤
      ((List.range len).filter fun c => decide (d ≤ dg c)).length := by
    refine List.Sublist.length_le ?_
    refine List.Sublist.trans (List.Sublist.filter _ (List.range_sublist.mpr hc)) ?_
    have e : ((List.range len).filter fun c' => decide (dg c' = d)) =
        ((List.range len).filter fun c => decide (d ≤ dg c)).filter fun c' => decide (dg c' = d) := by
      rw [List.filter_filter]; exact List.filter_congr fun c _ => by by_cases h : dg c = d <;> simp [h]
    rw [e]; exact List.filter_sublist
  omega

/-! ## The code -/

/-- The table holds `L` from its start. -/
def PermOk (m : Mem) (S : Addr) (L : List Nat) : Prop :=
  ∀ i (h : i < L.length), m (at' S (Impl.SlhDsa.X86_64.Verify.oPerm + i)) = BitVec.ofNat 8 L[i]

/-- What every state of `permTable` from `s₀` holds: `scratch` at `S` in
`rbx`, the other registers but its four, the regions, only the table
written, the digits `dg`. -/
structure PB (p : Params) (S : Addr) (dg : Nat → Nat) (s₀ t : State) : Prop where
  bx : t.gpr .rbx = S
  gpr : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → t.gpr g = s₀.gpr g
  rd : t.rd = s₀.rd
  wr : t.wr = s₀.wr
  frame : Frame [⟨at' S 3040, 128⟩] s₀.mem t.mem
  dig : ∀ c < p.len, (t.mem (at' S (Layout.oDigits + c))).toNat = dg c
  hw : (⟨S, 2 ^ 16⟩ : Region) ∈ t.wr

/-- The inner loop's invariant, at the measure `m = len - c`. -/
def II (p : Params) (S : Addr) (dg : Nat → Nat) (s₀ : State) (d m : Nat) (t : State) : Prop :=
  ∃ c, m = p.len - c ∧ c < p.len ∧ PB p S dg s₀ t ∧ t.gpr .rcx = BitVec.ofNat 64 d ∧
    t.gpr .rdx = BitVec.ofNat 64 c ∧ t.gpr .rsi = BitVec.ofNat 64 (lst p.len dg d c).length ∧
    PermOk t.mem S (lst p.len dg d c)

/-- Whether the chains go on after the one at the measure `m`. -/
def icont (p : Params) (m : Nat) : Bool := !decide (p.len - m + 1 = p.len)

/-- After the chains of digit `d`. -/
def IX (p : Params) (S : Addr) (dg : Nat → Nat) (s₀ : State) (d : Nat) (t : State) : Prop :=
  PB p S dg s₀ t ∧ t.gpr .rcx = BitVec.ofNat 64 d ∧
    t.gpr .rsi = BitVec.ofNat 64 (sortedBelow p.len dg (d + 1)).length ∧ PermOk t.mem S (sortedBelow p.len dg (d + 1))

/-- `((a ^ b) - 1) >> 63`: whether `a = b`. -/
theorem eqbit {a b : Nat} (ha : a < 16) (hb : b < 16) :
    ((BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b) - (1 : BitVec 32).signExtend 64) >>> 63 =
      BitVec.ofNat 64 (if a = b then 1 else 0) := by
  have e1 : (1 : BitVec 32).signExtend 64 = 1#64 := by decide
  rw [e1]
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

section
variable {p : Params} {S : Addr} {dg : Nat → Nat} {s₀ : State}

/-- One chain of the inner loop. -/
theorem istep (hlen : p.len ≤ 67) {d : Nat} (hd : d < 16) (hD : ∀ c < p.len, dg c ≤ 15) (m : Nat) (t : State)
    (h : II p S dg s₀ d m t) :
    WP isa (.block (Impl.SlhDsa.X86_64.Verify.permStep p)) t fun t' => isa.eval .ne t' = some (icont p m) ∧
      (icont p m = false → IX p S dg s₀ d t') ∧ (icont p m = true → m - 1 < m ∧ II p S dg s₀ d (m - 1) t') := by
  obtain ⟨c, rfl, hc, hb, hcx, hdx, hsi, hP⟩ := h
  have hpos : (lst p.len dg d c).length ≤ p.len := lst_len_le (by omega)
  have hw := hb.hw
  simp only [Impl.SlhDsa.X86_64.Verify.permStep]
  have hea₁ : t.ea { base := .rbx, index := some .rdx, scale := 1, disp := (Layout.oDigits : Int) } =
      at' S (Layout.oDigits + c) := by
    simp only [State.ea, hb.bx, hdx, BitVec.mul_one, BitVec.ofInt_natCast]
    rw [at', BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_comm]
  refine wp_movzx8 hea₁ (in_scr' hw (by rw [oDigits_eq]; omega)) fun s₁ u₁ => ?_
  refine Proof.Sha3.X86_64.wp_xor fun s₂ u₂ => wp_subi fun s₃ u₃ _ => wp_shri (by decide) (by decide) fun s₄ u₄ => ?_
  have hb₄ : s₄.gpr .rbx = S := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hb.bx]
  have hsi₄ : s₄.gpr .rsi = BitVec.ofNat 64 (lst p.len dg d c).length := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hsi]
  have hdx₄ : s₄.gpr .rdx = BitVec.ofNat 64 c := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hdx]
  have hax₄ : s₄.gpr .rax = BitVec.ofNat 64 (if dg c = d then 1 else 0) := by
    have hd' := hb.dig c hc
    have e : (t.mem (at' S (Layout.oDigits + c))).setWidth 64 = BitVec.ofNat 64 (dg c) := by
      apply BitVec.eq_of_toNat_eq; rw [← hd']; simp
    rw [u₄.gpr, u₃.gpr, u₂.gpr, u₁.gpr, u₁.other _ (by decide), hcx, e]
    exact eqbit (by have := hD c hc; omega) (by omega)
  have hea₂ : s₄.ea { base := .rbx, index := some .rsi, scale := 1, disp := (Impl.SlhDsa.X86_64.Verify.oPerm : Int) } =
      at' S (3040 + (lst p.len dg d c).length) := by
    simp only [State.ea, hb₄, hsi₄, BitVec.mul_one, BitVec.ofInt_natCast]
    rw [at', BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_comm, oPerm_eq]
  have hw₄ : s₄.wr = t.wr := by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr]
  refine wp_store8 hea₂ (by rw [hw₄]; exact in_scr hw (by omega)) fun s₅ g₅ m₅ r₅ w₅ => ?_
  refine wp_add fun s₆ u₆ => wp_addi fun s₇ u₇ => Levels.wp_cmpi fun s₈ g₈ m₈ r₈ w₈ z₈ => WP.block_nil ?_
  -- the values
  have hsi₈ : s₈.gpr .rsi = BitVec.ofNat 64 (lst p.len dg d (c + 1)).length := by
    rw [g₈, u₇.other _ (by decide), u₆.gpr, g₅, hsi₄, hax₄, lst_succ, List.length_append]
    by_cases h : dg c = d <;> simp [h, BitVec.ofNat_add]
  have hdx₇ : s₇.gpr .rdx = BitVec.ofNat 64 (c + 1) := by
    rw [u₇.gpr, u₆.other _ (by decide), g₅, hdx₄, show BitVec.signExtend 64 (1 : BitVec 32) = BitVec.ofNat 64 1 by decide,
      BitVec.ofNat_add]
  have hz : s₈.zf = some (decide (c + 1 = p.len)) := by
    rw [z₈, hdx₇, Levels.sx_ofNat (by omega), cmp_eq (by omega) (by omega)]
  have hm₈ : s₈.mem = t.mem.writeW (at' S (3040 + (lst p.len dg d c).length)) (BitVec.ofNat 8 c) := by
    rw [m₈, u₇.mem, u₆.mem, m₅, hdx₄, u₄.mem, u₃.mem, u₂.mem, u₁.mem, setw8]
  have F₈ : Frame [⟨at' S 3040, 128⟩] t.mem s₈.mem := by
    rw [hm₈]; exact (frame_writeW _ _ _).sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub S (by omega) (by omega)⟩
  have hb₈ : PB p S dg s₀ s₈ := by
    refine ⟨by rw [g₈, u₇.other _ (by decide), u₆.other _ (by decide), g₅, hb₄], fun g h1 h2 h3 h4 => ?_,
      by rw [r₈, u₇.rd, u₆.rd, r₅, u₄.rd, u₃.rd, u₂.rd, u₁.rd, hb.rd],
      by rw [w₈, u₇.wr, u₆.wr, w₅, hw₄, hb.wr], hb.frame.trans F₈, fun c' hc' => ?_,
      by rw [w₈, u₇.wr, u₆.wr, w₅, hw₄]; exact hw⟩
    · rw [g₈, u₇.other _ h3, u₆.other _ h4, g₅, u₄.other _ h1, u₃.other _ h1, u₂.other _ h1, u₁.other _ h1,
        hb.gpr _ h1 h2 h3 h4]
    · rw [frame_at F₈ fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        rw [oDigits_eq]; exact Offset.disjoint S (by omega) (by omega) (by omega)]
      exact hb.dig c' hc'
  have hP₈ : PermOk s₈.mem S (lst p.len dg d (c + 1)) := by
    intro i hi
    rw [hm₈]
    have hl := lst_succ p.len dg d c
    by_cases hil : i < (lst p.len dg d c).length
    · rw [writeB_other _ _ (ne_off S (by rw [oPerm_eq]; omega) (by omega) (by rw [oPerm_eq]; omega)), hP i hil]
      simp only [hl, List.getElem_append_left hil]
    · have hi' : i < (lst p.len dg d c ++ (if dg c = d then [c] else [])).length := by rw [← hl]; exact hi
      rw [List.length_append] at hi'
      by_cases h : dg c = d
      · simp only [h, ↓reduceIte, List.length_singleton] at hi'
        have e : i = (lst p.len dg d c).length := by omega
        subst e
        rw [oPerm_eq, writeB_self]
        simp only [hl, h, ↓reduceIte, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_cons_zero]
      · simp only [h, ↓reduceIte, List.length_nil] at hi'; omega
  have hcont : icont p (p.len - c) = !decide (c + 1 = p.len) := by
    simp only [icont, show p.len - (p.len - c) = c by omega]
  refine ⟨by show s₈.zf.map (!·) = _; rw [hz, hcont]; rfl, fun hf => ?_, fun ht => ?_⟩
  · rw [hcont] at hf
    have e : c + 1 = p.len := by simpa using hf
    have el : lst p.len dg d (c + 1) = sortedBelow p.len dg (d + 1) := by
      rw [e, lst, sortedBelow_succ, chainsOf]
    rw [el] at hsi₈ hP₈
    exact ⟨hb₈, by rw [g₈, u₇.other _ (by decide), u₆.other _ (by decide), g₅, u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hcx], hsi₈, hP₈⟩
  · rw [hcont] at ht
    have e : c + 1 ≠ p.len := by simpa using ht
    refine ⟨by omega, c + 1, by omega, by omega, hb₈, ?_, by rw [g₈, hdx₇], hsi₈, hP₈⟩
    rw [g₈, u₇.other _ (by decide), u₆.other _ (by decide), g₅, u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), hcx]

/-- The outer loop's invariant, at the measure `m = 16 - d`. -/
def OI (p : Params) (S : Addr) (dg : Nat → Nat) (s₀ : State) (m : Nat) (t : State) : Prop :=
  ∃ d, m = 16 - d ∧ d < 16 ∧ PB p S dg s₀ t ∧ t.gpr .rcx = BitVec.ofNat 64 d ∧
    t.gpr .rsi = BitVec.ofNat 64 (sortedBelow p.len dg d).length ∧ PermOk t.mem S (sortedBelow p.len dg d)

/-- Whether the digits go on after the one at the measure `m`. -/
def ocont (m : Nat) : Bool := !decide (16 - m + 1 = 16)

/-- The block before the inner loop: chain 0. -/
theorem ipre {d : Nat} {t : State} (hlen1 : 1 ≤ p.len) (h : OI p S dg s₀ (16 - d) t) (hd : d < 16) :
    WP isa (.block [.mov32 .rdx (.imm 0)]) t (II p S dg s₀ d (p.len - 0)) := by
  obtain ⟨d', e, _, hb, hcx, hsi, hP⟩ := h
  obtain rfl : d' = d := by omega
  refine wp_mov32i fun s₁ u₁ => WP.block_nil ?_
  have el : lst p.len dg d' 0 = sortedBelow p.len dg d' := by simp [lst]
  refine ⟨0, rfl, by omega, ⟨by rw [u₁.other _ (by decide), hb.bx], fun g h1 h2 h3 h4 => by
      rw [u₁.other _ h3, hb.gpr _ h1 h2 h3 h4], by rw [u₁.rd, hb.rd], by rw [u₁.wr, hb.wr],
      by rw [u₁.mem]; exact hb.frame, fun c hc => by rw [u₁.mem]; exact hb.dig c hc, by rw [u₁.wr]; exact hb.hw⟩,
    by rw [u₁.other _ (by decide), hcx], by rw [u₁.gpr]; rfl, by rw [u₁.other _ (by decide), hsi, el],
    by rw [u₁.mem, el]; exact hP⟩

/-- The block after the inner loop: `d + 1`. -/
theorem ipost {d : Nat} {t : State} (hd : d < 16) (h : IX p S dg s₀ d t) :
    WP isa (.block [.alu .add .rcx (.imm 1), .alu .cmp .rcx (.imm 16)]) t fun t' =>
      isa.eval .ne t' = some (ocont (16 - d)) ∧ (ocont (16 - d) = false → PB p S dg s₀ t' ∧
        PermOk t'.mem S (sortedBelow p.len dg 16)) ∧ (ocont (16 - d) = true → 16 - d - 1 < 16 - d ∧
        OI p S dg s₀ (16 - d - 1) t') := by
  obtain ⟨hb, hcx, hsi, hP⟩ := h
  refine wp_addi fun s₁ u₁ => Levels.wp_cmpi fun s₂ g₂ m₂ r₂ w₂ z₂ => WP.block_nil ?_
  have hcx₁ : s₁.gpr .rcx = BitVec.ofNat 64 (d + 1) := by
    rw [u₁.gpr, hcx, show BitVec.signExtend 64 (1 : BitVec 32) = BitVec.ofNat 64 1 by decide, BitVec.ofNat_add]
  have hz : s₂.zf = some (decide (d + 1 = 16)) := by
    rw [z₂, hcx₁, show BitVec.signExtend 64 (16 : BitVec 32) = BitVec.ofNat 64 16 by decide,
      cmp_eq (by omega) (by omega)]
  have hb₂ : PB p S dg s₀ s₂ :=
    ⟨by rw [g₂, u₁.other _ (by decide), hb.bx], fun g h1 h2 h3 h4 => by rw [g₂, u₁.other _ h2, hb.gpr _ h1 h2 h3 h4],
      by rw [r₂, u₁.rd, hb.rd], by rw [w₂, u₁.wr, hb.wr], by rw [m₂, u₁.mem]; exact hb.frame,
      fun c hc => by rw [m₂, u₁.mem]; exact hb.dig c hc, by rw [w₂, u₁.wr]; exact hb.hw⟩
  have hcont : ocont (16 - d) = !decide (d + 1 = 16) := by simp only [ocont, show 16 - (16 - d) = d by omega]
  refine ⟨by show s₂.zf.map (!·) = _; rw [hz, hcont]; rfl, fun hf => ?_, fun ht => ?_⟩
  · rw [hcont] at hf
    have e : d + 1 = 16 := by simpa using hf
    rw [e] at hP
    exact ⟨hb₂, by rw [m₂, u₁.mem]; exact hP⟩
  · rw [hcont] at ht
    have e : d + 1 ≠ 16 := by simpa using ht
    refine ⟨by omega, d + 1, by omega, by omega, hb₂, by rw [g₂, hcx₁], ?_, by rw [m₂, u₁.mem]; exact hP⟩
    rw [g₂, u₁.other _ (by decide), hsi]

/-- One digit of the outer loop. -/
theorem ostep (hlen1 : 1 ≤ p.len) (hlen : p.len ≤ 67) (hD : ∀ c < p.len, dg c ≤ 15) (m : Nat) (t : State)
    (h : OI p S dg s₀ m t) :
    WP isa (Impl.SlhDsa.X86_64.Verify.permDigit p) t fun t' => isa.eval .ne t' = some (ocont m) ∧
      (ocont m = false → PB p S dg s₀ t' ∧ PermOk t'.mem S (sortedBelow p.len dg 16)) ∧
      (ocont m = true → m - 1 < m ∧ OI p S dg s₀ (m - 1) t') := by
  obtain ⟨d, rfl, hd, hrest⟩ := id h
  unfold Impl.SlhDsa.X86_64.Verify.permDigit
  refine WP.seq (ipre hlen1 h hd |>.mono fun t₁ h₁ => ?_)
  refine WP.seq (Levels.wpLoop (icont p) (fun m => m - 1) (istep hlen hd hD) _ h₁ |>.mono fun t₂ h₂ => ?_)
  exact ipost hd h₂

end

/-- The table (`permTable`): the chains in the order of their digits
`dg`, every chain once. -/
theorem permTable_ok {p : Params} (hlen1 : 1 ≤ p.len) (hlen : p.len ≤ 67) {s : State} {S : Addr} {dg : Nat → Nat}
    (hbx : s.gpr .rbx = S) (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ s.wr)
    (hdg : ∀ c < p.len, (s.mem (at' S (Layout.oDigits + c))).toNat = dg c) (hD : ∀ c < p.len, dg c ≤ 15)
    {Q : State → Prop} (k : ∀ t, PB p S dg s t → PermOk t.mem S (sortedBelow p.len dg 16) → Q t) :
    WP isa (Impl.SlhDsa.X86_64.Verify.permTable p) s Q := by
  unfold Impl.SlhDsa.X86_64.Verify.permTable
  refine WP.seq (wp_mov32i fun s₁ u₁ => wp_mov32i fun s₂ u₂ => WP.block_nil ?_)
  have h₀ : OI p S dg s (16 - 0) s₂ := by
    refine ⟨0, rfl, by omega, ⟨by rw [u₂.other _ (by decide), u₁.other _ (by decide), hbx],
      fun g h1 h2 h3 h4 => by rw [u₂.other _ h4, u₁.other _ h2], by rw [u₂.rd, u₁.rd], by rw [u₂.wr, u₁.wr],
      by rw [u₂.mem, u₁.mem]; exact Frame.refl _ _, fun c hc => by rw [u₂.mem, u₁.mem]; exact hdg c hc,
      by rw [u₂.wr, u₁.wr]; exact hw⟩, by rw [u₂.other _ (by decide), u₁.gpr]; rfl, by rw [u₂.gpr]; simp [sortedBelow],
      fun i hi => by simp [sortedBelow] at hi⟩
  exact Levels.wpLoop ocont (fun m => m - 1) (ostep hlen1 hlen hD) _ h₀ |>.mono fun t ⟨hb, hP⟩ => k t hb hP

/-- What the table gives `groupLoop_ok`: each entry a chain, every chain an entry. -/
theorem permAt_facts {p : Params} (hlen : p.len ≤ 128) {dg : Nat → Nat} (hD : ∀ c < p.len, dg c ≤ 15) {m : Mem} {S : Addr}
    (hP : PermOk m S (sortedBelow p.len dg 16)) :
    (∀ i < p.len, permAt m S i < p.len) ∧ (∀ c < p.len, ∃ i < p.len, permAt m S i = c) := by
  have hL := sorted_length hD
  have e : ∀ i (h : i < p.len), permAt m S i = (sortedBelow p.len dg 16)[i]'(by rw [hL]; exact h) := fun i h => by
    have hx := sorted_lt 16 (List.getElem_mem (l := sortedBelow p.len dg 16) (by rw [hL]; exact h))
    rw [permAt, hP i (by rw [hL]; exact h), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun i hi => by rw [e i hi]; exact sorted_lt 16 (List.getElem_mem _), fun c hc => ?_⟩
  obtain ⟨i, hi, hic⟩ := sorted_surj hD hc
  exact ⟨i, hi, by rw [e i hi, hic]⟩

end VG.Proof.SlhDsa.X86_64
