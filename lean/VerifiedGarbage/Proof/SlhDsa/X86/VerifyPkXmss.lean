module

public import VerifiedGarbage.Proof.SlhDsa.X86.VerifyPkBase
public import VerifiedGarbage.Proof.SlhDsa.VerifySpec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.SlhDsa.Lemmas

/-!
# SLH-DSA on x86 (32-bit), `xmssPk`: the values

The values `xmssPk` computes, as functions of its entry state `s₀`: the
digits of the message (`Dg`), the chains in the order of their digits
(`permL`, a permutation of the chains: `permL_length`, `mem_permL`), each
lane's chain in a group (`grpC`), the least digit of a group (`tminK`), and
each chain's end (`chainEnd`). The digits, and with them every address,
branch and count, depend only on what the contract makes public
(`Dg_pub`).
-/

-- separate module: one stage of the proof of `xmssPk`, so that editing a stage rebuilds only it and the stages after it.

@[expose] public section

namespace VG.Proof.SlhDsa.X86.VerifyPk

open VG VG.X86
open VG.Proof.MlKem.X86 (E0)
open VG.Spec.Sha3 (bytesAt)
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.SlhDsa (adrsOf path)

/-- The facts of the parameter sets `xmssPk` is proven for (SLH-DSA-SHAKE-128s,
-128f and -256s). -/
structure XP (p : Params) : Prop where
  n : p.n = 16 ∨ p.n = 32
  fam : FamOk p
  w : p.lgw = 4
  len : p.len = 2 * p.n + 3
  hp1 : 1 ≤ p.hp
  hp : p.hp ≤ 16

theorem XP.n32 {p : Params} (h : XP p) : p.n ≤ 32 := by have := h.n; omega
theorem XP.len67 {p : Params} (h : XP p) : p.len ≤ 67 := by have := h.n; have := h.len; omega

/-! ## Numbers sorted by a key -/

/-- The numbers below `L` whose key `f` is below `d`, by key, stably. -/
def sortedBy (f : Nat → Nat) (L d : Nat) : List Nat :=
  (List.range d).flatMap fun d' => (List.range L).filter fun c => f c = d'

theorem filter_lt_succ (f : Nat → Nat) (d : Nat) :
    ∀ L, ((List.range L).filter fun c => decide (f c < d + 1)).length =
      ((List.range L).filter fun c => decide (f c < d)).length + ((List.range L).filter fun c => f c = d).length
  | 0 => rfl
  | L + 1 => by
    simp only [List.range_succ, List.filter_append, List.length_append, filter_lt_succ f d L]
    by_cases h : f L = d
    · simp [h]; omega
    · by_cases h' : f L < d
      · simp [h, h', show f L < d + 1 by omega]; omega
      · simp [h, h', show ¬ f L < d + 1 by omega]

theorem sortedBy_length' (f : Nat → Nat) (L : Nat) :
    ∀ d, (sortedBy f L d).length = ((List.range L).filter fun c => decide (f c < d)).length
  | 0 => by
    simp only [sortedBy, List.range_zero, List.flatMap_nil, List.length_nil, Nat.not_lt_zero, decide_false]
    induction L with
    | zero => rfl
    | succ L ih => rw [List.range_succ, List.filter_append, List.length_append, ← ih]; rfl
  | d + 1 => by
    rw [sortedBy, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ← sortedBy,
      sortedBy_length' f L d, filter_lt_succ]

theorem sortedBy_length {f : Nat → Nat} {L K : Nat} (h : ∀ c < L, f c < K) : (sortedBy f L K).length = L := by
  rw [sortedBy_length', List.filter_eq_self.mpr fun c hc => by
    simp only [decide_eq_true_eq]; exact h c (List.mem_range.mp hc), List.length_range]

theorem mem_sortedBy {f : Nat → Nat} {L d c : Nat} : c ∈ sortedBy f L d ↔ c < L ∧ f c < d := by
  simp only [sortedBy, List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨d', hd, hc, rfl⟩; exact ⟨hc, hd⟩
  · rintro ⟨hc, hd⟩; exact ⟨_, hd, hc, rfl⟩

/-! ## The values -/

section XValues
variable (p : Params) (s₀ : State)

/-- The message. -/
def msgS : List Byte := bytesAt s₀.mem (at' (scrA s₀) Layout.oMsg) p.n

/-- Digit `i` of the message. -/
def Dg (i : Nat) : Nat := (wotsDigits p (msgS p s₀)).getD i 0

/-- The key pair. -/
def idxN : Nat := (arg s₀ 1).toNat

/-- The XMSS signature. -/
def sigX : List Byte := bytesAt s₀.mem ((arg s₀ 0).setWidth 64) p.xmssSigLen

/-- The table before chain `c` of the pass for digit `d`. -/
def permPre (d c : Nat) : List Nat :=
  sortedBy (Dg p s₀) p.len d ++ (List.range c).filter fun c' => Dg p s₀ c' = d

/-- The chains in the order of their digits. -/
def permL : List Nat := sortedBy (Dg p s₀) p.len 16

/-- Place `i` of the table. -/
def permAt (i : Nat) : Nat := (permL p s₀).getD i 0

/-- Lane `k'`'s chain in group `g`. -/
def grpC (g k' : Nat) : Nat := permAt p s₀ (min (4 * g + k') (p.len - 1))

/-- The least digit of the first `j` lanes of group `g`, and 15. -/
def tminK (g j : Nat) : Nat := (List.range j).foldl (fun t k' => min t (Dg p s₀ (grpC p s₀ g k'))) 15

/-- Chain `c`'s signature value. -/
def sigC (c : Nat) : List Byte := chunk (sigX p s₀) p.n c

/-- Chain `c`'s address. -/
def chAdrs (c : Nat) : Adrs := adrsOf (a16S p s₀) 0 (idxN s₀) c 0

/-- A lane of chain `c` after the steps of its group from `t₀` below `j`. -/
def laneV (c t₀ j : Nat) : List Byte :=
  (List.range (j - t₀)).foldl (fun v j' => if t₀ + j' < Dg p s₀ c then sigC p s₀ c else
    F p (pkS p s₀) (adrsOf (a16S p s₀) 0 (idxN s₀) c (t₀ + j')) v) (sigC p s₀ c)

/-- Chain `c`'s end. -/
def chainEnd (c : Nat) : List Byte :=
  chain p (sigC p s₀ c) (Dg p s₀ c) (15 - Dg p s₀ c) (pkS p s₀) (chAdrs p s₀ c)

end XValues

theorem Dg_lt {p : Params} (hx : XP p) (s₀ : State) (i : Nat) : Dg p s₀ i < 16 := by
  have := Proof.SlhDsa.wotsDigits_getD_lt (p := p) (msgS p s₀) i
  simp only [Params.w, hx.w] at this; exact this

theorem permL_length {p : Params} (hx : XP p) (s₀ : State) : (permL p s₀).length = p.len :=
  sortedBy_length fun c _ => Dg_lt hx s₀ c

theorem mem_permL {p : Params} (hx : XP p) (s₀ : State) {c : Nat} : c ∈ permL p s₀ ↔ c < p.len := by
  rw [permL, mem_sortedBy]; exact ⟨fun h => h.1, fun h => ⟨h, Dg_lt hx s₀ c⟩⟩

theorem permAt_lt {p : Params} (hx : XP p) (s₀ : State) {i : Nat} (hi : i < p.len) : permAt p s₀ i < p.len := by
  have hl := permL_length hx s₀
  rw [permAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact (mem_permL hx s₀).mp (List.getElem_mem _)

theorem grpC_lt {p : Params} (hx : XP p) (s₀ : State) (g k' : Nat) : grpC p s₀ g k' < p.len := by
  have := hx.len
  exact permAt_lt hx s₀ (by omega)

/-- Every chain is at some place of the table. -/
theorem permAt_surj {p : Params} (hx : XP p) (s₀ : State) {c : Nat} (hc : c < p.len) :
    ∃ i < p.len, permAt p s₀ i = c := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp ((mem_permL hx s₀).mpr hc)
  refine ⟨i, by rw [permL_length hx] at hi; exact hi, ?_⟩
  rw [permAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, e]

/-- `xmssPk`'s precondition and public data, for `thash4`'s stack `stk4`. -/
abbrev XPre (p : Params) (stk4 : Nat) : State → Prop := (xmssPkContract p (stk4 + 36)).pre
abbrev XPub (p : Params) (stk4 : Nat) : State → State → Prop := (xmssPkContract p (stk4 + 36)).pub

theorem XPre.base {p : Params} {stk4 : Nat} {s₀ : State} (h : XPre p stk4 s₀) : Base p stk4 p.xmssSigLen s₀ :=
  ⟨h.1, h.2.1⟩

theorem msgS_pub {p : Params} {stk4 : Nat} {s₀ s₀' : State} (hp : XPub p stk4 s₀ s₀') : msgS p s₀ = msgS p s₀' :=
  hp.2.2.2.2.2

theorem Dg_pub {p : Params} {stk4 : Nat} {s₀ s₀' : State} (hp : XPub p stk4 s₀ s₀') : Dg p s₀ = Dg p s₀' := by
  funext i; simp only [Dg, msgS_pub hp]

theorem permAt_pub {p : Params} {stk4 : Nat} {s₀ s₀' : State} (hp : XPub p stk4 s₀ s₀') :
    permAt p s₀ = permAt p s₀' := by
  funext i; simp only [permAt, permL, Dg_pub hp]

theorem grpC_pub {p : Params} {stk4 : Nat} {s₀ s₀' : State} (hp : XPub p stk4 s₀ s₀') :
    grpC p s₀ = grpC p s₀' := by
  funext g k'; simp only [grpC, permAt_pub hp]

theorem tminK_pub {p : Params} {stk4 : Nat} {s₀ s₀' : State} (hp : XPub p stk4 s₀ s₀') :
    tminK p s₀ = tminK p s₀' := by
  funext g j; simp only [tminK, grpC_pub hp, Dg_pub hp]

theorem permPre_pub {p : Params} {stk4 : Nat} {s₀ s₀' : State} (hp : XPub p stk4 s₀ s₀') :
    permPre p s₀ = permPre p s₀' := by
  funext d c; simp only [permPre, Dg_pub hp]

/-- Variable `i` of frame 1. -/
abbrev V1 (s₀ : State) (m : Mem) (i : Nat) : BitVec 32 := m.readW (at' (scrA s₀) (Layout.oVar 1 i)) 32

section Agree
variable {p : Params} {stk4 : Nat} {s₀ s₀' s s' : State}

theorem xg_ebx (hp : XPub p stk4 s₀ s₀') (hb : Body p stk4 s₀ s) (hb' : Body p stk4 s₀' s') :
    s.gpr .ebx = s'.gpr .ebx := by rw [hb.ebx, hb'.ebx, hp.1]

theorem xg_esp (hp : XPub p stk4 s₀ s₀') (hb : Body p stk4 s₀ s) (hb' : Body p stk4 s₀' s') :
    s.gpr .esp = s'.gpr .esp := by rw [hb.esp, hb'.esp]; simp only [E0, hp.2.1]

theorem xpub_regs (_ : XPre p stk4 s₀) (_ : XPre p stk4 s₀') (hp : XPub p stk4 s₀ s₀') :
    s₀.gpr .ebx = s₀'.gpr .ebx ∧ s₀.gpr .esp = s₀'.gpr .esp := ⟨hp.1, hp.2.1⟩

end Agree

end VG.Proof.SlhDsa.X86.VerifyPk
