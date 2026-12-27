module

public import VerifiedGarbage.Proof.SlhDsa.X86.LevelsGroup
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.SlhDsa.X86.Copy

/-!
# SLH-DSA on x86 (32-bit), `levels`: a height, and the heights

`nextHeight` (`next_piece`): the variables of the next height, halved, and
`z + 1`; a whole height (`height_piece`): the scan, `halve`, the level and
`nextHeight`, from `HI k` to `HI (k + 1)`; and the loop of heights
(`heights_piece`).
-/

-- separate module: the heights' composition, rebuilt without the groups' proofs.

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Levels

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Impl.SlhDsa.X86.Tree
open VG.Proof.MlKem.X86 (Piece P0 E0)

section
variable {p : Params} {stack : Nat}

theorem div_succ (x k : Nat) : x / 2 ^ k / 2 = x / 2 ^ (k + 1) := by
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ]

/-- `nextHeight`: the variables of height `Z0 + k + 1` and `z + 1`; ZF set
once a single node is left. -/
theorem next_piece (hn : p.n = 16 ∨ p.n = 32) (hs : 16 ≤ stack) {H k : Nat} (hk : k < H) :
    Piece (PreH p stack H) (Pub p stack) (LI p stack k ((2 ^ (H - k) / 2 + 3) / 4))
      (fun s₀ s => HI p stack (k + 1) s₀ s ∧ isa.eval .ne s = some (decide (k + 1 < H))) (.block nextHeight) := by
  refine pieceSse [.ebx] (fun s₀ t ⟨hp, hH⟩ ht => ?_) (fun s₀ s₀' t t' _ _ hpub a a' r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [a.core.ebx, a'.core.ebx, pub_ebx hpub]) next_ct
  have hc := ht.core
  have hfit := hp.scr_fit
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hkh : k < heightsOf s₀ := by rw [hH]; exact hk
  have ha : ∀ i < 16, addr (s₀.gpr .ebx) (Layout.oVar 4 i) = at' (SA s₀) (Layout.oVar 4 i) := fun i hi =>
    scr_addr hfit (by rw [oVar4]; omega_using [hi])
  have hin : ∀ (u : State), u.rd = t.rd → u.wr = t.wr → ∀ i < 16,
      InRegions (u.rd ++ u.wr) (addr (s₀.gpr .ebx) (Layout.oVar 4 i)) 4 := fun u h₁ h₂ i hi => by
    rw [h₁, h₂, ha i hi]; exact hc.scrIn hp (by rw [oVar4]; omega_using [hi])
  have hinW : ∀ (u : State), u.wr = t.wr → ∀ i < 16, InRegions u.wr (addr (s₀.gpr .ebx) (Layout.oVar 4 i)) 4 :=
    fun u h₂ i hi => by rw [h₂, ha i hi]; exact hc.scrInW hp (by rw [oVar4]; omega_using [hi])
  simp only [nextHeight, halveVar, var, List.cons_append, List.nil_append]
  refine wp_ldm (b := .ebx) (B := s₀.gpr .ebx) (o := Layout.oVar 4 0) hc.ebx (hin t rfl rfl 0 (by decide))
    fun t₁ u₁ => wp_shr ⟨by decide, by decide⟩ fun t₂ u₂ _ => ?_
  refine wp_stm (b := .ebx) (B := s₀.gpr .ebx) (o := Layout.oVar 4 0) (by rw [u₂.other _ (by decide),
    u₁.other _ (by decide), hc.ebx]) (hinW _ (by rw [u₂.wr, u₁.wr]) 0 (by decide)) fun t₃ u₃ => ?_
  refine wp_ldm (b := .ebx) (B := s₀.gpr .ebx) (o := Layout.oVar 4 5) (by rw [u₃.gpr, u₂.other _ (by decide),
    u₁.other _ (by decide), hc.ebx]) (hin _ (by rw [u₃.rd, u₂.rd, u₁.rd]) (by rw [u₃.wr, u₂.wr, u₁.wr]) 5 (by decide))
    fun t₄ u₄ => wp_shr ⟨by decide, by decide⟩ fun t₅ u₅ _ => ?_
  refine wp_stm (b := .ebx) (B := s₀.gpr .ebx) (o := Layout.oVar 4 5) (by rw [u₅.other _ (by decide),
    u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), hc.ebx])
    (hinW _ (by rw [u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]) 5 (by decide)) fun t₆ u₆ => ?_
  have hb₆ : t₆.gpr .ebx = s₀.gpr .ebx := by
    rw [u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide),
      u₁.other _ (by decide), hc.ebx]
  have hr₆ : t₆.rd = t.rd := by rw [u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd]
  have hw₆ : t₆.wr = t.wr := by rw [u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]
  refine wp_ldm (b := .ebx) (B := s₀.gpr .ebx) (o := Layout.oVar 4 6) hb₆ (hin _ hr₆ hw₆ 6 (by decide))
    fun t₇ u₇ => wp_shr ⟨by decide, by decide⟩ fun t₈ u₈ _ => ?_
  refine wp_stm (b := .ebx) (B := s₀.gpr .ebx) (o := Layout.oVar 4 6) (by rw [u₈.other _ (by decide),
    u₇.other _ (by decide), hb₆]) (hinW _ (by rw [u₈.wr, u₇.wr, hw₆]) 6 (by decide)) fun t₉ u₉ => ?_
  refine wp_ldm (b := .ebx) (B := s₀.gpr .ebx) (o := Layout.oVar 4 1) (by rw [u₉.gpr, u₈.other _ (by decide),
    u₇.other _ (by decide), hb₆]) (hin _ (by rw [u₉.rd, u₈.rd, u₇.rd, hr₆]) (by rw [u₉.wr, u₈.wr, u₇.wr, hw₆]) 1 (by decide))
    fun tA uA => wp_addi fun t₁₀ u₁₀ => ?_
  refine wp_stm (b := .ebx) (B := s₀.gpr .ebx) (o := Layout.oVar 4 1) (by rw [u₁₀.other _ (by decide),
    uA.other _ (by decide), u₉.gpr, u₈.other _ (by decide), u₇.other _ (by decide), hb₆])
    (hinW _ (by rw [u₁₀.wr, uA.wr, u₉.wr, u₈.wr, u₇.wr, hw₆]) 1 (by decide)) fun tB uB => ?_
  refine wp_cmpi fun t₁₁ u₁₁ _ z₁₁ => WP.block_nil ?_
  -- the three writes
  have f₃ : Frame [⟨at' (SA s₀) (Layout.oVar 4 0), 4⟩] t.mem t₃.mem := by
    rw [u₃.mem, u₂.mem, u₁.mem, ha 0 (by decide)]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have f₆ : Frame [⟨at' (SA s₀) (Layout.oVar 4 5), 4⟩] t₃.mem t₆.mem := by
    rw [u₆.mem, u₅.mem, u₄.mem, ha 5 (by decide)]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have f₉ : Frame [⟨at' (SA s₀) (Layout.oVar 4 6), 4⟩] t₆.mem t₉.mem := by
    rw [u₉.mem, u₈.mem, u₇.mem, ha 6 (by decide)]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have dv : ∀ i j, i ≠ j → i < 16 → j < 16 → ∀ r ∈ [(⟨at' (SA s₀) (Layout.oVar 4 j), 4⟩ : Region)],
      Region.Disjoint ⟨at' (SA s₀) (Layout.oVar 4 i), 4⟩ r := fun i j h hi hj r hr => by
    rw [List.mem_singleton.mp hr]
    exact Offset.disjoint _ (by rw [oVar4, oVar4]; omega_using [h]) (by rw [oVar4]; omega_using [hi])
      (by rw [oVar4]; omega_using [hj])
  have f₁₂ : Frame [⟨at' (SA s₀) (Layout.oVar 4 1), 4⟩] t₉.mem t₁₁.mem := by
    rw [u₁₁.mem, uB.mem, u₁₀.mem, uA.mem, ha 1 (by decide)]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have hfr : Frame [⟨at' (SA s₀) (Layout.oVar 4 0), 4⟩, ⟨at' (SA s₀) (Layout.oVar 4 5), 4⟩,
      ⟨at' (SA s₀) (Layout.oVar 4 6), 4⟩, ⟨at' (SA s₀) (Layout.oVar 4 1), 4⟩] t.mem t₁₁.mem :=
    (((f₃.mono fun r hr => by simp only [List.mem_singleton] at hr; simp [hr]).trans
      (f₆.mono fun r hr => by simp only [List.mem_singleton] at hr; simp [hr])).trans
      (f₉.mono fun r hr => by simp only [List.mem_singleton] at hr; simp [hr])).trans
      (f₁₂.mono fun r hr => by simp only [List.mem_singleton] at hr; simp [hr])
  have d3 : ∀ X : Region, (∀ i ∈ [0, 5, 6, 1], Region.Disjoint X ⟨at' (SA s₀) (Layout.oVar 4 i), 4⟩) →
      ∀ r ∈ [(⟨at' (SA s₀) (Layout.oVar 4 0), 4⟩ : Region), ⟨at' (SA s₀) (Layout.oVar 4 5), 4⟩,
        ⟨at' (SA s₀) (Layout.oVar 4 6), 4⟩, ⟨at' (SA s₀) (Layout.oVar 4 1), 4⟩], Region.Disjoint X r := fun X h r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h' | h' | h' | h' <;> rw [h']
    exacts [h 0 (by simp), h 5 (by simp), h 6 (by simp), h 1 (by simp)]
  have hreg : ∀ g, g ≠ .eax → t₁₁.gpr g = t.gpr g := fun g h₁ => by
    rw [u₁₁.gpr, uB.gpr, u₁₀.other _ h₁, uA.other _ h₁, u₉.gpr, u₈.other _ h₁, u₇.other _ h₁, u₆.gpr, u₅.other _ h₁,
      u₄.other _ h₁, u₃.gpr, u₂.other _ h₁, u₁.other _ h₁]
  have hcnt : cnt s₀ k / 2 = cnt s₀ (k + 1) := by
    simp only [cnt]
    rw [show heightsOf s₀ - k = heightsOf s₀ - (k + 1) + 1 by omega_using [hkh], Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
  have hc14 : cnt s₀ (k + 1) < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide)
    (show heightsOf s₀ - (k + 1) ≤ 14 by have := hp.hz; omega_using [this])) (by decide)
  have hlt : ∀ i, V s₀ i < 2 ^ 32 := fun i => (VW s₀ i).isLt
  -- the halved variables
  have v0 : vr s₀ t₁₁.mem 0 = BitVec.ofNat 32 (V s₀ 0 / 2 ^ (k + 1)) := by
    show t₁₁.mem.readW (at' (SA s₀) (Layout.oVar 4 0)) 32 = _
    rw [readW_off f₁₂ (dv 0 1 (by decide) (by decide) (by decide)), readW_off f₉ (dv 0 6 (by decide) (by decide) (by decide)), readW_off f₆ (dv 0 5 (by decide) (by decide) (by decide)),
      u₃.mem, ← ha 0 (by decide), Mem.readW_writeW_self32, u₂.gpr, u₁.gpr, ha 0 (by decide),
      show t.mem.readW (at' (SA s₀) (Layout.oVar 4 0)) 32 = _ from ht.vars.1,
      shr1 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hlt 0)), div_succ]
  have v5 : vr s₀ t₁₁.mem 5 = BitVec.ofNat 32 (V s₀ 5 / 2 ^ (k + 1)) := by
    show t₁₁.mem.readW (at' (SA s₀) (Layout.oVar 4 5)) 32 = _
    rw [readW_off f₁₂ (dv 5 1 (by decide) (by decide) (by decide)), readW_off f₉ (dv 5 6 (by decide) (by decide) (by decide)), u₆.mem, ← ha 5 (by decide),
      Mem.readW_writeW_self32, u₅.gpr, u₄.gpr, ha 5 (by decide), readW_off f₃ (dv 5 0 (by decide) (by decide) (by decide)),
      show t.mem.readW (at' (SA s₀) (Layout.oVar 4 5)) 32 = _ from ht.vars.2.1,
      shr1 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hlt 5)), div_succ]
  have v6 : vr s₀ t₁₁.mem 6 = BitVec.ofNat 32 (V s₀ 6 / 2 ^ (k + 1)) := by
    show t₁₁.mem.readW (at' (SA s₀) (Layout.oVar 4 6)) 32 = _
    rw [readW_off f₁₂ (dv 6 1 (by decide) (by decide) (by decide)), u₉.mem, ← ha 6 (by decide), Mem.readW_writeW_self32, u₈.gpr, u₇.gpr, ha 6 (by decide),
      readW_off f₆ (dv 6 5 (by decide) (by decide) (by decide)), readW_off f₃ (dv 6 0 (by decide) (by decide) (by decide)),
      show t.mem.readW (at' (SA s₀) (Layout.oVar 4 6)) 32 = _ from ht.vars.2.2.1,
      shr1 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hlt 6)), div_succ]
  have v1 : vr s₀ t₁₁.mem 1 = BitVec.ofNat 32 (Z0 s₀ + (k + 1)) := by
    show t₁₁.mem.readW (at' (SA s₀) (Layout.oVar 4 1)) 32 = _
    rw [u₁₁.mem, uB.mem, ← ha 1 (by decide), Mem.readW_writeW_self32, u₁₀.gpr, uA.gpr, ha 1 (by decide),
      readW_off f₉ (dv 1 6 (by decide) (by decide) (by decide)), readW_off f₆ (dv 1 5 (by decide) (by decide) (by decide)),
      readW_off f₃ (dv 1 0 (by decide) (by decide) (by decide)),
      show t.mem.readW (at' (SA s₀) (Layout.oVar 4 1)) 32 = _ from ht.vars.2.2.2.2.2,
      show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, BitVec.ofNat_add_ofNat, Nat.add_assoc]
  have v78 : ∀ i ∈ [7, 8], vr s₀ t₁₁.mem i = vr s₀ t.mem i := fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    exact readW_off hfr (d3 _ fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      exact Offset.disjoint _ (by rw [oVar4, oVar4]; omega_using [hi, hj]) (by rw [oVar4]; omega_using [hi])
        (by rw [oVar4]; omega_using [hj]))
  have hG : cnt s₀ k / 2 ≤ 4 * ((2 ^ (H - k) / 2 + 3) / 4) := by simp only [cnt, hH]; omega_using []
  refine ⟨⟨hc.next (by rw [hreg _ (by decide)]) (by rw [hreg _ (by decide)])
      (by rw [u₁₁.rd, uB.rd, u₁₀.rd, uA.rd, u₉.rd, u₈.rd, u₇.rd, hr₆])
      (by rw [u₁₁.wr, uB.wr, u₁₀.wr, uA.wr, u₉.wr, u₈.wr, u₇.wr, hw₆]) hfr
      (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h <;> rw [h] <;> exact sub_f4 (by rw [oVar4] <;> omega_using []) (by rw [oVar4] <;> omega_using [])),
    by rw [hreg _ (by decide), ht.esi, hcnt],
    ⟨v0, v5, v6, by rw [v78 7 (by simp)]; exact ht.vars.2.2.2.1, by rw [v78 8 (by simp)]; exact ht.vars.2.2.2.2.1, v1⟩,
    ?_, ht.auth.frame hp hkh hfr (d3 _ fun i hi => (hp.scr_disj hs (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rw [oVar4, show Layout.oSigTmp = 32160 from rfl]; omega_using [hi])).1.symm)⟩, ?_⟩
  · -- the nodes of the next height
    have hn' := ht.fresh.frame hp (by
      have := hp.cnt; simp only [cnt, Cn] at this ⊢; rw [this]
      exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_add_right_of_le (Nat.le_trans (Nat.div_le_self _ _)
        (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))))) hfr
      (d3 _ fun i hi => Offset.disjoint _ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rw [oVar4]; omega_using [hi]) (by decide)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rw [oVar4]; omega_using [hi]))
    rw [Nat.min_eq_right hG, hcnt] at hn'
    exact hn'
  · -- the flag
    show t₁₁.zf.map (!·) = _
    rw [z₁₁, uB.gpr, u₁₀.other _ (by decide), uA.other _ (by decide), u₉.gpr, u₈.other _ (by decide), u₇.other _ (by decide), u₆.gpr,
      u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), ht.esi,
      hcnt, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, sub_beq hc14 (by decide)]
    simp only [Option.map_some, Option.some.injEq]
    have : cnt s₀ (k + 1) = 1 ↔ ¬ k + 1 < H := by
      simp only [cnt, hH]
      constructor
      · intro h h'
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ H - (k + 1) by omega_using [h'])
        omega_using [this, h]
      · intro h; rw [show H - (k + 1) = 0 by omega_using [h, hk]]
    by_cases h : k + 1 < H
    · rw [decide_eq_false (fun e => (this.mp e) h), decide_eq_true h]; rfl
    · rw [decide_eq_true (this.mpr h), decide_eq_false h]; rfl

/-- Height `Z0 + k`: the scan, `halve`, the level, `nextHeight`. -/
theorem height_piece {L : Layout} (hL : L.n = p.n) (hn : p.n = 16 ∨ p.n = 32) (hf : FamOk p) {stk4 : Nat}
    (hst : stk4 + 36 ≤ stack) {t4name : String} {t4 : Prog isa}
    (hv : Verified X86.target t4 (thash4Contract (famOf p) p.n stk4)) (hsp : NoSp t4) (hsu : stackUse t4 ≤ stk4)
    {H k : Nat} (hk : k < H) :
    Piece (PreH p stack H) (Pub p stack) (HI p stack k)
      (fun s₀ s => HI p stack (k + 1) s₀ s ∧ isa.eval .ne s = some (decide (k + 1 < H))) (heightBody L t4name t4) :=
  have hs : 16 ≤ stack := by omega_using [hst]
  Piece.seq (scanInit_piece hL hn hs hk) (Piece.seq (scan_piece hL hn hs hk) (Piece.seq (halve_piece hL hn hs hk)
    (Piece.seq (level_piece hL hn hf hst hv hsp hsu hk) (next_piece hn hs hk))))

/-- The heights. -/
theorem heights_piece {L : Layout} (hL : L.n = p.n) (hn : p.n = 16 ∨ p.n = 32) (hf : FamOk p) {stk4 : Nat}
    (hst : stk4 + 36 ≤ stack) {t4name : String} {t4 : Prog isa}
    (hv : Verified X86.target t4 (thash4Contract (famOf p) p.n stk4)) (hsp : NoSp t4) (hsu : stackUse t4 ≤ stk4)
    {H : Nat} (hH : 0 < H) :
    Piece (PreH p stack H) (Pub p stack) (HI p stack 0) (HI p stack H) (.loop (heightBody L t4name t4) .ne) :=
  Piece.loop (fun k => HI p stack k) hH fun _ hk => height_piece hL hn hf hst hv hsp hsu hk

end

end VG.Proof.SlhDsa.X86.Levels
