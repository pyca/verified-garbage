module

public import VerifiedGarbage.Proof.SlhDsa.X86.LevelsLane
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.SlhDsa.ForsSpec

/-!
# SLH-DSA on x86 (32-bit), `levels`: a group of four nodes, and a level

`levelBody`: the lanes of nodes `4g` to `4g + 3` of height `Z0 + k + 1`
(`lanes_piece`), four `H`s (`call_piece`), and their outputs to the nodes
(`out_piece`); and the loop of groups (`level_piece`), from the invariant
`LI` of the level.
-/

-- separate module: the groups' proofs, rebuilt without the heights' composition.

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Levels

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout thashCall)
open VG.Impl.SlhDsa.X86.Tree
open VG.Proof.MlKem.X86 (Piece P0 E0)

section
variable {p : Params} {stack : Nat} {s₀ : State}

/-- The outputs of the four lanes to the four nodes from `dst`. -/
theorem outs4_wp (hp : Pre p stack s₀) {L : Layout} (hL : L.n = p.n) (hn : p.n = 16 ∨ p.n = 32) {dst : Nat}
    {t : State} (hb : t.gpr .ebx = s₀.gpr .ebx) (hw : (⟨SA s₀, scratchLen⟩ : Region) ∈ t.wr)
    (hedx : t.gpr .edx = s₀.gpr .ebx + BitVec.ofNat 32 dst) (hd₀ : 12640 ≤ dst) (hd : dst + 4 * p.n ≤ 65536) :
    WP isa (.block ((List.range 4).flatMap fun kk =>
        Impl.SlhDsa.X86.copyWords .edx (L.n * kk) .ebx (Layout.laneA kk + L.msgOff) (L.n / 4))) t fun t' =>
      (∀ g, g ≠ .eax → t'.gpr g = t.gpr g) ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧
      Frame [⟨at' (SA s₀) dst, 4 * p.n⟩] t.mem t'.mem ∧
      ∀ kk < 4, bytesAt t'.mem (at' (SA s₀) (dst + p.n * kk)) p.n =
        bytesAt t.mem (at' (SA s₀) (Layout.laneA kk + p.n + 32)) p.n := by
  have hfit := hp.scr_fit
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have e4 := n4 hn
  have hT : (s₀.gpr .ebx + BitVec.ofNat 32 dst).setWidth 64 = at' (SA s₀) dst := scr64 hfit (by omega_using [hd, hn])
  refine WP.mono (wp_range_flatMap (M := isa) (N := 4) (fun kk (u : State) => (∀ g, g ≠ .eax → u.gpr g = t.gpr g) ∧
      u.rd = t.rd ∧ u.wr = t.wr ∧ Frame [⟨at' (SA s₀) dst, 4 * p.n⟩] t.mem u.mem ∧
      ∀ kk' < kk, bytesAt u.mem (at' (SA s₀) (dst + p.n * kk')) p.n =
        bytesAt t.mem (at' (SA s₀) (Layout.laneA kk' + p.n + 32)) p.n)
    (fun kk u hk ⟨gu, ru, wu, fu, lu⟩ => ?_) 4 (Nat.le_refl _) t
    ⟨fun _ _ => rfl, rfl, rfl, Frame.refl _ _, fun _ h => absurd h (by omega_using [])⟩)
    fun t' h => h
  have hla : Layout.laneA kk + 128 ≤ 3808 := by rw [laneA_eq]; omega_using [hk]
  have hnk : p.n * kk + p.n ≤ 4 * p.n := by
    have := Nat.mul_le_mul_left p.n (show kk + 1 ≤ 4 by omega_using [hk])
    rw [Nat.mul_add, Nat.mul_one] at this; omega_using [this]
  refine WP.mono (copy_ok (t := .edx) (sr := .ebx) (T := s₀.gpr .ebx + BitVec.ofNat 32 dst) (Sr := s₀.gpr .ebx)
    (d₁ := Layout.laneA kk + L.msgOff) (d₂ := L.n * kk) (by decide) (by decide) (L.n / 4) u (by rw [gu _ (by decide), hedx]) (by rw [gu _ (by decide), hb])
    (by rw [scr_toNat hfit (by omega_using [hd, hn]), hL, e4]; omega_using [hfit, hd, hnk])
    (by rw [hL, e4, Layout.msgOff, hL]; omega_using [hfit, hla, hn32])
    (by rw [ru, wu, hL, e4, Layout.msgOff, hL]; exact scrIn' hw (by omega_using [hla, hn32]))
    (by
      rw [wu, hT, add_add, hL, e4]
      exact ⟨_, hw, Offset.contains_base _ (by simp only [scratchLen]; omega_using [hd, hnk]) (by omega_using [hd, hnk])⟩)
    (by
      rw [hT, add_add, hL, e4, Layout.msgOff, hL]
      exact Offset.disjoint _ (by omega_using [hla, hd₀, hn32]) (by omega_using [hla, hn32]) (by omega_using [hd, hnk])))
    fun u' ⟨g', r', w', c', f'⟩ => ?_
  rw [hT, hL, e4, Layout.msgOff, hL] at c'
  rw [hT, hL, e4, at'_add] at f'
  have hsub : Region.Sub ⟨at' (SA s₀) (dst + p.n * kk), p.n⟩ ⟨at' (SA s₀) dst, 4 * p.n⟩ :=
    Offset.sub _ (by omega_using []) (by omega_using [hnk])
  refine ⟨fun g hg => by rw [g' _ hg, gu _ hg], by rw [r', ru], by rw [w', wu],
    fu.trans (f'.sub fun r hr => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hr]; exact hsub⟩),
    fun kk' hk' => ?_⟩
  rcases Nat.lt_or_ge kk' kk with h | h
  · have hlt : p.n * kk' + p.n ≤ p.n * kk := by
      have := Nat.mul_le_mul_left p.n (show kk' + 1 ≤ kk by omega_using [h])
      rw [Nat.mul_add, Nat.mul_one] at this; omega_using [this]
    rw [bytes_keep f' (fun r hr => by
        rw [List.mem_singleton.mp hr]
        exact Offset.disjoint _ (.inl (by omega_using [hlt])) (by omega_using [hd, hnk, hlt]) (by omega_using [hd, hnk]))
      (by omega_using [hn32])]
    exact lu kk' h
  · obtain rfl : kk' = kk := by omega_using [h, hk']
    refine (bytesAt_eq_of fun i hi => ?_).trans (bytes_keep fu (fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact Offset.disjoint _ (by omega_using [hla, hd₀, hn32]) (by omega_using [hla, hn32]) (by omega_using [hd]))
      (by omega_using [hn32]))
    rw [← at'_add (SA s₀) dst (p.n * kk'), c' i hi, Nat.add_assoc (Layout.laneA kk') p.n 32]

end

variable (p : Params) (stack : Nat)

/-- After the four `H`s of group `g`. -/
def GT (stk4 len : Nat) (k g : Nat) (s₀ s' : State) : Prop :=
  ∃ s, GA p stack k g s₀ s ∧ TPost (famOf p) p.n Layout.oA Layout.strideA len stk4 s s'

section
variable {p : Params} {stack : Nat} {s₀ : State}

/-- What a call of `thash4` changes is within `Wr`. -/
theorem thash_wr (hp : Pre p stack s₀) {stk4 : Nat} (hst : stk4 + 36 ≤ stack) :
    ∀ r ∈ thashChanges (s₀.gpr .ebx) p.n Layout.oA Layout.strideA stk4 (E1 s₀), ∃ r' ∈ Wr p stack s₀, Region.Sub r r' := by
  intro r hr
  simp only [thashChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ⟨kk, hk, rfl⟩ | rfl | rfl | rfl | rfl
  · refine ⟨laneR p s₀ kk, by
      simp only [Wr, levelsChanges, List.mem_append, List.mem_map]; exact .inl (.inl ⟨kk, List.mem_range.mpr hk, rfl⟩), ?_⟩
    exact Offset.sub _ (by rw [laneA_eq]; simp only [Layout.oA, Layout.strideA]; omega_using [])
      (by rw [laneA_eq]; simp only [Layout.oA, Layout.strideA]; omega_using [])
  · exact ⟨⟨SA s₀, 1600⟩, by simp [Wr, levelsChanges], Offset.sub_base _ (by decide)⟩
  · exact ⟨⟨at' (SA s₀) 2368, 32⟩, by simp [Wr, levelsChanges], Region.sub_prefix (by decide)⟩
  · exact ⟨⟨at' (SA s₀) Layout.oKeccak, 512⟩, by simp [Wr, levelsChanges], fun _ h => h⟩
  · exact ⟨below (E1 s₀) (stack - 16), by simp [Wr],
      below_sub (by omega_using [hst]) (by
        rw [show E1 s₀ = E0 s₀ - BitVec.ofNat 32 16 from rfl, sub_toNat (hp.sp16 (by omega_using [hst]))]
        have := hp.regs.sp; simp only [E0]; omega_using [this])⟩

/-- A part of `scratch` apart from the lanes, `work` and `ks` is apart from what a call changes. -/
theorem thash_disj (hp : Pre p stack s₀) (hn32 : p.n ≤ 32) {stk4 : Nat} (hst : stk4 + 36 ≤ stack) {o l : Nat}
    (h : (2400 ≤ o ∧ o + l ≤ 3296) ∨ (3808 ≤ o ∧ o + l ≤ 31648)) :
    ∀ r ∈ thashChanges (s₀.gpr .ebx) p.n Layout.oA Layout.strideA stk4 (E1 s₀), Region.Disjoint ⟨at' (SA s₀) o, l⟩ r := by
  intro r hr
  simp only [thashChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ⟨kk, hk, rfl⟩ | rfl | rfl | rfl | rfl
  · exact Offset.disjoint _ (by simp only [Layout.oA, Layout.strideA]; omega_using [h, hk, hn32]) (by omega_using [h])
      (by simp only [Layout.oA, Layout.strideA]; omega_using [hk, hn32])
  · exact Offset.disjoint _ (by omega_using [h]) (by omega_using [h]) (by decide)
  · exact Offset.disjoint _ (e := 2368) (k := workLen - 2368) (by simp only [workLen]; omega_using [h]) (by omega_using [h])
      (by decide)
  · exact Offset.disjoint _ (by rw [show Layout.oKeccak = 31648 from rfl]; omega_using [h]) (by omega_using [h]) (by decide)
  · exact (hp.scr_disj (by omega_using [hst]) (by rw [show Layout.oSigTmp = 32160 from rfl]; omega_using [h])).2.1.sub_right
      (below_sub (by omega_using [hst]) (by
        rw [show E1 s₀ = E0 s₀ - BitVec.ofNat 32 16 from rfl, sub_toNat (hp.sp16 (by omega_using [hst]))]
        have := hp.regs.sp; simp only [E0]; omega_using [this]))

/-- The path is apart from what a call changes. -/
theorem thash_disj_auth (hp : Pre p stack s₀) (hn32 : p.n ≤ 32) {stk4 : Nat} (hst : stk4 + 36 ≤ stack) :
    ∀ r ∈ thashChanges (s₀.gpr .ebx) p.n Layout.oA Layout.strideA stk4 (E1 s₀),
      Region.Disjoint ⟨AU s₀, heightsOf s₀ * p.n⟩ r := by
  intro r hr
  simp only [thashChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ⟨kk, hk, rfl⟩ | rfl | rfl | rfl | rfl
  · exact (hp.scr_disj (by omega_using [hst]) (by
      simp only [Layout.oA, Layout.strideA, show Layout.oSigTmp = 32160 from rfl]; omega_using [hk, hn32])).1.symm
  · exact hp.regs.out_scr.sub_right (Offset.sub_base _ (by decide))
  · exact (hp.scr_disj (o := 2368) (l := workLen - 2368) (by omega_using [hst]) (by decide)).1.symm
  · exact (hp.scr_disj (by omega_using [hst]) (by decide)).1.symm
  · exact (hp.regs.stk_out.sub_left (below_inner (sp := E0 s₀) (k := 16) (by omega_using [hst]) hp.regs.sp)).symm

/-- The four `H`s of a group. -/
theorem call_piece {L : Layout} (hL : L.n = p.n) (hn : p.n = 16 ∨ p.n = 32) (hf : FamOk p) {stk4 : Nat}
    (hst : stk4 + 36 ≤ stack) {t4name : String} {t4 : Prog isa}
    (hv : Verified X86.target t4 (thash4Contract (famOf p) p.n stk4)) (hsp : NoSp t4) (hsu : stackUse t4 ≤ stk4)
    {H k g : Nat} :
    Piece (PreH p stack H) (Pub p stack) (GA p stack k g) (GT p stack stk4 (3 * L.n + 32) k g)
      (thashCall t4name t4 Layout.oA Layout.strideA (3 * L.n + 32)) := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  refine thashCall_piece hv hsp hsu ⟨by decide, by decide, by simp only [Layout.strideA]; omega_using [hn32],
      by omega_using [], by rw [hL]; rcases hn with h | h <;> rw [h], by rw [hL]; simp only [Layout.strideA]; omega_using [hn32],
      by rw [hL]; exact hf.lenH⟩
    (fun s₀ => s₀.gpr .ebx) (fun s₀ => E1 s₀) (fun s₀ s ⟨hp, _⟩ h => ⟨h.core.tc hp hn32 hst, h.core.ebx, h.core.esp⟩)
    (fun s₀ s₀' _ _ hpub => ⟨pub_ebx hpub, pub_E1 hpub⟩)

/-- Node `q` of height `Z0 + k + 1`, from nodes `2q` and `2q + 1` of height `Z0 + k`. -/
theorem up_succ_getD (hp : Pre p stack s₀) (base : Nat) {k q : Nat} (hk : k < heightsOf s₀) (hq : q < cnt s₀ k / 2) :
    (up p s₀ base (k + 1)).getD q [] =
      H p (pk0 p s₀) (nodeAdrs (a0 p s₀) (V s₀ 7) (V s₀ 8) (Z0 s₀ + k + 1) (base / 2 ^ (Z0 s₀ + k + 1) + q))
        ((up p s₀ base k).getD (2 * q) [] ++ (up p s₀ base k).getD (2 * q + 1) []) := by
  have hl := up_length hp base (Nat.le_of_lt hk)
  rw [up, X86_64.Levels.upNodes_succ, X86_64.Levels.getD_step _ _ _ _ _ _ _ _ (by rw [← up, hl]; exact hq)]
  rfl

/-- The output of lane `kk` after the call: node `4g + kk` of height `Z0 + k + 1`. -/
theorem lane_out (hp : Pre p stack s₀) (hn : p.n = 16 ∨ p.n = 32) (hf : FamOk p) (hs : 16 ≤ stack) {L : Layout}
    (hL : L.n = p.n) {stk4 k g : Nat} (hk : k < heightsOf s₀) {s₁ t : State} (ga : GA p stack k g s₀ s₁)
    (tp : TPost (famOf p) p.n Layout.oA Layout.strideA (3 * L.n + 32) stk4 s₁ t) {kk : Nat} (hkk : kk < 4)
    (hq : 4 * g + kk < cnt s₀ k / 2) {base : Nat} (hb : V s₀ 6 = base / 2 ^ (Z0 s₀ + 1)) :
    bytesAt t.mem (at' (SA s₀) (Layout.laneA kk + p.n + 32)) p.n = (up p s₀ base (k + 1)).getD (4 * g + kk) [] := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hE := ga.core.env hp hn32 hs
  have ho := tp.out (pk0 p s₀) (by rw [ga.core.ebx]; exact hE.rc) kk hkk
  have e1 : Layout.oA + kk * Layout.strideA = Layout.laneA kk := by
    rw [laneA_eq]; simp only [Layout.oA, Layout.strideA]; omega_using []
  rw [ga.core.ebx, hL, e1] at ho
  refine ho.trans ?_
  rw [show sAt (s₀.gpr .ebx) (Layout.laneA kk) = at' (SA s₀) (Layout.laneA kk) from rfl, ga.lane kk hkk,
    hf.tw.H _ _ _ (Pre.pk0_len (p := p) (s₀ := s₀)) (Proof.SlhDsa.fld_length (Pre.a0_len (p := p) (s₀ := s₀)) _ _ _ _),
    up_succ_getD hp base hk hq, X86_64.Fors.nodeAdrs_fld (Pre.a0_len (p := p) (s₀ := s₀))]
  have hc : cnt s₀ k ≤ Cn s₀ := by
    simp only [cnt, Cn, hp.cnt]; exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  congr 1
  · congr 1
    rw [hb, Nat.div_div_eq_div_mul, ← Nat.pow_add, show Z0 s₀ + 1 + k = Z0 s₀ + k + 1 by omega_using []]
    omega_using []
  · rw [show 2 * p.n = p.n + p.n by omega_using [], bytesAt_add, add_add,
      show 2 * (4 * g + kk) * p.n + p.n = (2 * (4 * g + kk) + 1) * p.n by rw [Nat.add_mul, Nat.one_mul],
      ga.old base hb _ (by omega_using []) (by omega_using [hq]), ga.old base hb _ (by omega_using []) (by omega_using [hq])]

/-- The outputs of a group to its nodes; then `j + 4`, CF set while there are more. -/
theorem out_piece {L : Layout} (hL : L.n = p.n) (hn : p.n = 16 ∨ p.n = 32) (hf : FamOk p) {stk4 : Nat}
    (hst : stk4 + 36 ≤ stack) {H k g : Nat} (hk : k < H) (hg : 4 * g < 2 ^ (H - k) / 2) :
    Piece (PreH p stack H) (Pub p stack) (GT p stack stk4 (3 * L.n + 32) k g)
      (fun s₀ s => LI p stack k (g + 1) s₀ s ∧ isa.eval .b s = some (decide (g + 1 < (2 ^ (H - k) / 2 + 3) / 4)))
      (.block (levelOut L)) := by
  have hs : 16 ≤ stack := by omega_using [hst]
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  rw [levelOut_eq]
  refine Piece.taint2 [.esp] [.ebx, .edx]
    (fun s₀ s => s.gpr .ebx = s₀.gpr .ebx ∧ s.gpr .edx = s₀.gpr .ebx + BitVec.ofNat 32 (noOf s₀ + 4 * g * p.n))
    (fun s₀ t ⟨hp, hH⟩ ⟨s₁, ga, tp⟩ => ?_)
    (fun s₀ s₀' t t' _ _ hpub ⟨s₁, a, ta⟩ ⟨s₁', a', ta'⟩ r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      rw [ta.cs .esp (by decide), ta'.cs .esp (by decide), a.core.esp, a'.core.esp, pub_E1 hpub])
    (fun s₀ s₀' t t' _ _ hpub a a' r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [a.1, a'.1, pub_ebx hpub]
      · rw [a.2, a'.2, pub_ebx hpub, pub_noOf hpub])
    (outA_ct (by rw [hL]; exact hn)) (outB_ct (by rw [hL]; exact hn))
  -- the state after the call
  have hfit := hp.scr_fit
  obtain ⟨hno, hno₁, hno₂⟩ := hp.no
  have hkh : k < heightsOf s₀ := by rw [hH]; exact hk
  have hcn : 2 ^ (H - k) ≤ Cn s₀ := by rw [hp.cnt, hH]; exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hcnt : cnt s₀ k = 2 ^ (H - k) := by simp only [cnt, hH]
  have tfr := tp.frame
  rw [ga.core.ebx, ga.core.esp] at tfr
  have hc : Core p stack s₀ t := ga.core.next (tp.cs .ebx (by decide)) (tp.cs .esp (by decide)) tp.rd tp.wr tfr
    (thash_wr hp hst)
  have hNR : ∀ r ∈ thashChanges (s₀.gpr .ebx) p.n Layout.oA Layout.strideA stk4 (E1 s₀), Region.Disjoint (NR s₀) r :=
    thash_disj hp hn32 hst (.inr ⟨by decide, by decide⟩)
  have hhi : cnt s₀ k ≤ Cn s₀ + 8 := by omega_using [hcnt, hcn]
  have vars₁ := ga.vars.frame tfr fun i hi => thash_disj hp hn32 hst (.inl ⟨by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rw [oVar4]; omega_using [hi], by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rw [oVar4]; omega_using [hi]⟩)
  have auth₁ := ga.auth.frame hp hkh tfr (thash_disj_auth hp hn32 hst)
  have fresh₁ := ga.fresh.frame hp (by omega_using [hhi]) tfr hNR
  have old₁ := ga.old.frame hp hhi tfr hNR
  -- the pointer to the group's nodes
  have hdst : noOf s₀ + 4 * g * p.n + 4 * p.n ≤ noOf s₀ + (Cn s₀ + 8) * p.n := by
    have := Nat.mul_le_mul_right p.n (show 4 * g + 4 ≤ Cn s₀ + 8 by omega_using [hg, hcn])
    rw [Nat.add_mul] at this; omega_using [this]
  simp only [outA, aNodes, Impl.SlhDsa.X86.argAt, Impl.SlhDsa.X86.mulN, List.cons_append, List.nil_append]
  refine wp_mov fun t₁ u₁ => wp_imul3 fun t₂ u₂ => ?_
  refine wp_addm (b := .esp) (B := t.gpr .esp) (o := 20 + 4 * 0) (by rw [u₂.other _ (by decide), u₁.other _ (by decide)])
    (by rw [u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact hc.argIn hp (by decide)) fun t₃ u₃ => WP.block_nil ?_
  have hA : arg s₀ 0 = s₀.gpr .ebx + BitVec.ofNat 32 (noOf s₀) :=
    scr_ptr hfit (by omega_using [hno₂]) (by rw [← hno])
  have hreg : ∀ r, r ≠ .edx → t₃.gpr r = t.gpr r := fun r h => by rw [u₃.other _ h, u₂.other _ h, u₁.other _ h]
  have hm₃ : t₃.mem = t.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  have hedi : t.gpr .edi = BitVec.ofNat 32 (4 * g) := by rw [tp.cs .edi (by decide), ga.edi]
  have hedx : t₃.gpr .edx = s₀.gpr .ebx + BitVec.ofNat 32 (noOf s₀ + 4 * g * p.n) := by
    rw [u₃.gpr, u₂.gpr, u₁.gpr, u₂.mem, u₁.mem, hc.arg hp hn32 hs (by decide), hedi, hL]
    exact mul_add_ptr hA
  refine ⟨⟨by rw [hreg _ (by decide), hc.ebx], hedx⟩, ?_⟩
  simp only [outB]
  refine WP.block_append (WP.mono (outs4_wp hp hL hn (dst := noOf s₀ + 4 * g * p.n) (by rw [hreg _ (by decide), hc.ebx])
    (by rw [u₃.wr, u₂.wr, u₁.wr]; exact hc.scr_wr hp) hedx (by omega_using [hno₁]) (by omega_using [hdst, hno₂]))
    fun t₄ ⟨g₄, r₄, w₄, f₄, o₄⟩ => ?_)
  refine wp_addi fun t₅ u₅ => wp_cmp fun t₆ u₆ c₆ _ => WP.block_nil ?_
  rw [hm₃] at f₄ o₄
  have hm₆ : t₆.mem = t₄.mem := by rw [u₆.mem, u₅.mem]
  have hfr : Frame [⟨at' (SA s₀) (noOf s₀ + 4 * g * p.n), 4 * p.n⟩] t.mem t₆.mem := by rw [hm₆]; exact f₄
  have hreg₆ : ∀ r, r ≠ .eax → r ≠ .edx → r ≠ .edi → t₆.gpr r = t.gpr r := fun r h₁ h₂ h₃ => by
    rw [u₆.gpr, u₅.other _ h₃, g₄ _ h₁, hreg _ h₂]
  have hedi₆ : t₅.gpr .edi = BitVec.ofNat 32 (4 * (g + 1)) := by
    rw [u₅.gpr, g₄ _ (by decide), hreg _ (by decide), hedi, show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl,
      BitVec.ofNat_add_ofNat, show 4 * g + 4 = 4 * (g + 1) by omega_using []]
  have hesi : t.gpr .esi = BitVec.ofNat 32 (cnt s₀ k / 2) := by rw [tp.cs .esi (by decide), ga.esi]
  -- the slots written are apart from the variables, the path, and the other nodes
  have dslot : ∀ a l, (a + l ≤ noOf s₀ + 4 * g * p.n ∨ noOf s₀ + 4 * g * p.n + 4 * p.n ≤ a) → a + l ≤ 65536 →
      ∀ r ∈ [(⟨at' (SA s₀) (noOf s₀ + 4 * g * p.n), 4 * p.n⟩ : Region)], Region.Disjoint ⟨at' (SA s₀) a, l⟩ r :=
    fun a l h h₁ r hr => by
      rw [List.mem_singleton.mp hr]
      exact Offset.disjoint _ h (by omega_using [h₁]) (by omega_using [hdst, hno₂])
  have hc14 : cnt s₀ k < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide)
    (show heightsOf s₀ - k ≤ 14 by have := hp.hz; omega_using [this])) (by decide)
  refine ⟨⟨hc.next (by rw [hreg₆ _ (by decide) (by decide) (by decide)]) (by rw [hreg₆ _ (by decide) (by decide) (by decide)])
      (by rw [u₆.rd, u₅.rd, r₄, u₃.rd, u₂.rd, u₁.rd]) (by rw [u₆.wr, u₅.wr, w₄, u₃.wr, u₂.wr, u₁.wr]) hfr
      (fun r hr => ⟨_, wr_nodes, by
        rw [List.mem_singleton.mp hr, hno]
        exact Offset.sub _ (by omega_using []) (by omega_using [hdst])⟩),
    by rw [hreg₆ _ (by decide) (by decide) (by decide), hesi],
    by rw [hreg₆ _ (by decide) (by decide) (by decide), tp.cs .ebp (by decide), ga.ebp],
    by rw [u₆.gpr, hedi₆],
    vars₁.frame hfr fun i hi => dslot _ _ (.inl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rw [oVar4]; omega_using [hi, hno₁])) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rw [oVar4]; omega_using [hi]),
    auth₁.frame hp hkh hfr fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact (hp.scr_disj hs (by rw [show Layout.oSigTmp = 32160 from rfl]; omega_using [hdst, hno₂])).1.symm,
    ?_, ?_⟩, ?_⟩
  · -- the nodes of the height above
    intro base hb q _ hq
    by_cases hq₁ : q < 4 * g
    · rw [hno, at'_add, bytes_keep hfr (dslot _ _ (.inl (by
          have := Nat.mul_le_mul_right p.n (show q + 1 ≤ 4 * g by omega_using [hq₁])
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at this
          rw [Nat.mul_assoc]; omega_using [this])) (by
          have := Nat.mul_le_mul_right p.n (show q + 1 ≤ Cn s₀ + 8 by omega_using [hq₁, hg, hcn])
          rw [Nat.add_mul, Nat.one_mul] at this; omega_using [this, hno₂])) (by omega_using [hn32]), ← at'_add, ← hno]
      exact fresh₁ base hb q (Nat.zero_le _) (by omega_using [hq₁, hq])
    · obtain ⟨kk, rfl⟩ : ∃ kk, q = 4 * g + kk := ⟨q - 4 * g, by omega_using [hq₁]⟩
      have hkk : kk < 4 := by omega_using [hq]
      rw [hno, at'_add, show noOf s₀ + (4 * g + kk) * p.n = noOf s₀ + 4 * g * p.n + p.n * kk by
          rw [Nat.add_mul, Nat.mul_comm kk]; omega_using [],
        hm₆, o₄ kk hkk]
      exact lane_out hp hn hf hs hL hkh ga tp hkk (by omega_using [hq]) hb
  · -- the nodes of the height, from `8(g + 1)`
    intro base hb i h₁ h₂
    have hi : (i + 1) * p.n ≤ (Cn s₀ + 8) * p.n := Nat.mul_le_mul_right _ (by omega_using [h₂, hhi])
    rw [Nat.add_mul, Nat.one_mul] at hi
    rw [hno, at'_add, bytes_keep hfr (dslot _ _ (.inr (by
        have := Nat.mul_le_mul_right p.n (show 4 * g + 4 ≤ i by omega_using [h₁])
        rw [Nat.add_mul, Nat.mul_assoc] at this
        rw [Nat.mul_assoc]; omega_using [this])) (by omega_using [hi, hno₂])) (by omega_using [hn32]), ← at'_add, ← hno]
    exact old₁ base hb i (by omega_using [h₁]) h₂
  · -- the flag
    show t₆.cf = _
    rw [c₆, hedi₆, u₅.other _ (by decide), g₄ _ (by decide), hreg _ (by decide), hesi,
      toNat_ofNat_lt (by omega_using [hg, hc14, hcnt]), toNat_ofNat_lt (by omega_using [hc14]), hcnt]
    congr 1
    exact decide_eq_decide.mpr (by omega_using [])

/-- Group `g` of the level above height `Z0 + k`. -/
theorem group_piece {L : Layout} (hL : L.n = p.n) (hn : p.n = 16 ∨ p.n = 32) (hf : FamOk p) {stk4 : Nat}
    (hst : stk4 + 36 ≤ stack) {t4name : String} {t4 : Prog isa}
    (hv : Verified X86.target t4 (thash4Contract (famOf p) p.n stk4)) (hsp : NoSp t4) (hsu : stackUse t4 ≤ stk4)
    {H k g : Nat} (hk : k < H) (hg : g < (2 ^ (H - k) / 2 + 3) / 4) :
    Piece (PreH p stack H) (Pub p stack) (LI p stack k g)
      (fun s₀ s => LI p stack k (g + 1) s₀ s ∧ isa.eval .b s = some (decide (g + 1 < (2 ^ (H - k) / 2 + 3) / 4)))
      (levelBody L t4name t4) := by
  have hg' : 4 * g < 2 ^ (H - k) / 2 := by omega_using [hg]
  exact Piece.seq (lanes_piece hL hn (by omega_using [hst]) hk hg')
    (Piece.seq (call_piece hL hn hf hst hv hsp hsu) (out_piece hL hn hf hst hk hg'))

/-- The level above height `Z0 + k`: its groups. -/
theorem level_piece {L : Layout} (hL : L.n = p.n) (hn : p.n = 16 ∨ p.n = 32) (hf : FamOk p) {stk4 : Nat}
    (hst : stk4 + 36 ≤ stack) {t4name : String} {t4 : Prog isa}
    (hv : Verified X86.target t4 (thash4Contract (famOf p) p.n stk4)) (hsp : NoSp t4) (hsu : stackUse t4 ≤ stk4)
    {H k : Nat} (hk : k < H) :
    Piece (PreH p stack H) (Pub p stack) (LI p stack k 0) (LI p stack k ((2 ^ (H - k) / 2 + 3) / 4))
      (.loop (levelBody L t4name t4) .b) := by
  have h2 : 2 ≤ 2 ^ (H - k) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ H - k by omega_using [hk]); simpa using this
  exact Piece.loop (fun g => LI p stack k g) (by omega_using [h2])
    fun _ hg => group_piece hL hn hf hst hv hsp hsu hk hg

end

end VG.Proof.SlhDsa.X86.Levels
