module

-- separate module: the leaves of a FORS subtree, a stage of `forsSign`'s proof rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.ForsBase
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on RISC-V: `forsSign`, four leaves

`leafBody` (`Impl/SlhDsa/RISCV64/Fors.lean`): the lanes `A` set up for the
private key values of leaves `X` to `X + 3` (`lanes_ok`), `thash4` on them
(`PRF`), each value XORed into the signature's under the mask of its leaf
being the tree's index (`caps_ok`), the lanes' type set to `FORS_TREE`
(`types_ok`), `thash4` on them (`F`), the leaves to the nodes (`outs_ok`):
`leaf_ok`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.ForsSign

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Proof.SlhDsa (fld)

variable {p : Params}

/-- Leaf `x` of the FORS trees, as the code computes it. -/
abbrev leafv (p : Params) (pkSeed a16 skSeed : List Byte) (kp x : Nat) : List Byte :=
  F p pkSeed (fld a16 3 kp 0 x) (prf p pkSeed skSeed (fld a16 6 kp 0 x))

/-- Byte `j` of the private key value of leaf `x`. -/
abbrev skv (p : Params) (pkSeed a16 skSeed : List Byte) (kp x j : Nat) : Byte :=
  (prf p pkSeed skSeed (fld a16 6 kp 0 x)).getD j 0

theorem zero_xor8 (x : Byte) : (0 : Byte) ^^^ x = x := BitVec.zero_xor

/-- A lane across a frame apart from its fields and message. -/
theorem LaneF.frame (hz : Sz p) {m m' : Mem} {S : Addr} {k ty κ z x : Nat} {M : List Byte}
    (hl : LaneF p m S k ty κ z x M) {rs : List Region} (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, Region.Disjoint (Levels.lR p S k) r) : LaneF p m' S k ty κ z x M := by
  have hn := hz.n32
  have e : ∀ {o l : Nat}, 16 ≤ o → o + l ≤ 2 * p.n + 32 → Levels.la p m' S k o l = Levels.la p m S k o l :=
    fun h₁ h₂ => bytesAt_frame hf (fun r hr => (hd r hr).sub_left (Levels.lR_sub h₁ h₂)) (by omega_using [h₂, hn])
  exact ⟨by rw [e (by decide) (by omega_using [])]; exact hl.f16, by rw [e (by decide) (by omega_using [])]; exact hl.f20,
    by rw [e (by decide) (by omega_using [])]; exact hl.f24, by rw [e (by decide) (by omega_using [])]; exact hl.f28,
    by rw [e (by decide) (by omega_using [])]; exact hl.msg⟩

/-- Two lanes' regions. -/
theorem lR_disj (hz : Sz p) (S : Addr) {k k' : Nat} (hk : k < 4) (hk' : k' < 4) (hne : k ≠ k') :
    Region.Disjoint (Levels.lR p S k) (Levels.lR p S k') := by
  have hn := hz.n32
  refine disj_scr S ?_ (by rw [laneA_eq]; omega_using [hk, hn]) (by rw [laneA_eq]; omega_using [hk', hn])
  rw [laneA_eq, laneA_eq]
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact .inl (by omega_using [h, hn])
  · exact .inr (by omega_using [h, hn])

section
variable {σ : State} {S SIG : Addr} {kp : Nat} {pkSeed a16 skSeed : List Byte}
  {hE : Entry p σ S SIG kp pkSeed a16 skSeed} {t₀ : State}

/-- The lanes for the private key values of leaves `X` to `X + 3`, `X = V + U + J`. -/
theorem lanes_ok (hF : Front p σ S SIG kp t₀) {V U J : Nat} {t : State} (hb : Base hE t₀ t)
    (h9 : t.gpr .s9 = BitVec.ofNat 64 V) (h7 : t.gpr .s7 = BitVec.ofNat 64 U) (h8 : t.gpr .s8 = BitVec.ofNat 64 J)
    (hX : V + U + J + 3 < 2 ^ 32) :
    WP isa (.block (([.add .t2 .s9 .s7, .add .t2 .t2 .s8] : List Instr) ++
        (List.range 4).flatMap (fun k' => Fors.leafAdrs ⟨p.n, p.len⟩ 6 k' ++
          copyWords .s2 (Layout.laneA k' + (⟨p.n, p.len⟩ : Layout).msgOff) .s2 Layout.oSkSeed (p.n / 8)))) t
      fun t' => Base hE t₀ t' ∧ Keep [.t0, .t2, .t3, .t6] t t' ∧
        (∀ k < 4, LaneF p t'.mem S k 6 kp 0 (V + U + J + k) skSeed) ∧
        Frame ((List.range 4).map (Levels.lR p S)) t.mem t'.mem := by
  simp only [List.cons_append, List.nil_append]
  refine wp_add fun t₁ u₁ => wp_add fun t₂ u₂ => ?_
  have O₂ : Only [.t2] t t₂ := ((upd_only u₁).trans (upd_only u₂)).mono (by decide)
  have h2 : t₂.gpr .t2 = BitVec.ofNat 64 (V + U + J) := by
    rw [u₂.gpr, u₁.gpr, u₁.other .s8 (by decide), h9, h7, h8, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  refine WP.mono (wp_range_flatMap 4 (P := fun K u => Base hE t₀ u ∧ Keep [.t0, .t3, .t6] t₂ u ∧
      (∀ k < K, LaneF p u.mem S k 6 kp 0 (V + U + J + k) skSeed) ∧
      Frame ((List.range K).map (Levels.lR p S)) t₂.mem u.mem)
    ⟨hb.only O₂ (by decide), Keep.refl _ _, fun _ h => absurd h (by omega_using []), by simpa using Frame.refl [] t₂.mem⟩
    fun K hK u ⟨hbu, hgu, hlu, hfu⟩ => ?_) fun u ⟨hbu, hgu, hlu, hfu⟩ =>
      ⟨hbu, (O₂.keep.trans hgu).mono (by decide), hlu, by rw [← O₂.mem]; exact hfu⟩
  refine WP.mono (skLane_ok (X := V + U + J) hF hK hbu (by rw [hgu.gpr _ (by decide), h2]) (by omega_using [hX, hK]))
    fun u' ⟨hb', hg', hl', hf'⟩ => ⟨hb', (hgu.trans hg').mono (by decide), fun k hk => ?_, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
    · exact (hlu k hk').frame hE.hz hf' fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact lR_disj hE.hz S (by omega_using [hk', hK]) hK (by omega_using [hk'])
    · exact hl'
  · rw [List.range_succ, List.map_append, List.map_singleton]
    exact Levels.frame_cat hfu hf'

end

/-! ## The capture of the private key values -/

theorem captureSk_eq (L : Layout) : Fors.captureSk L =
    ([.logic .xor .t4 .t1 .s4] : List Instr) ++ maskZero .t4 .t5 ++ xorWordsU .s6 .t0 L.msgOff .t4 (L.n / 8) ++
      ([.addi .t1 .t1 1, .addi .t0 .t0 Layout.strideA, .sub .t5 .t1 .t3, .addi .t5 .t5 (-4)] : List Instr) := rfl

theorem ofNat_sub_ne_zero {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b != 0) = !decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0 := fun e => h (by
      have := congrArg (· + BitVec.ofNat 64 b) e
      rw [BitVec.sub_add_cancel] at this
      have h2 : BitVec.ofNat 64 a = BitVec.ofNat 64 b := this.trans (by simp)
      have := congrArg BitVec.toNat h2
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)
    rw [decide_eq_false h]; simpa using this

/-- A range of the signature is in `allw`. -/
theorem sig_allw (S SIG sp : Addr) {d l : Nat} (h : d + l ≤ p.forsSigLen) :
    ∃ R ∈ allw p S SIG sp, Region.Sub ⟨SIG + BitVec.ofNat 64 d, l⟩ R :=
  ⟨_, by simp [allw], Offset.sub_base SIG h⟩

/-- The byte `q` of lane `k`'s message. -/
abbrev lb (p : Params) (S : Addr) (m : Mem) (k q : Nat) : Byte := m (at' S (Layout.laneA k + p.n + 32) + BitVec.ofNat 64 q)

section
variable {σ : State} {S SIG : Addr} {kp : Nat} {pkSeed a16 skSeed : List Byte}
  {hE : Entry p σ S SIG kp pkSeed a16 skSeed} {t₀ : State}

/-- The registers the captures change. -/
abbrev CR : List Reg := [.t4, .t5, .t6, .a5, .a6, .a7, .t1, .t0]

/-- Lane `K`'s private key value (the lane at `t0`, its index `U + J + K` in
`t1`) XORed into the `n` bytes at `SIG + d` under the mask of `U + J + K =
idx`; then the next lane's. -/
theorem capK_ok {U J idx K d : Nat} {t : State} (hb : Base hE t₀ t) (hK : K < 4)
    (h3 : t.gpr .t3 = BitVec.ofNat 64 (U + J)) (h1 : t.gpr .t1 = BitVec.ofNat 64 (U + J + K))
    (h0 : t.gpr .t0 = at' S (Layout.laneA K)) (h4 : t.gpr .s4 = BitVec.ofNat 64 idx)
    (h6 : t.gpr .s6 = SIG + BitVec.ofNat 64 d) (hidx : idx < 2 ^ 32) (hUJ : U + J + 3 < 2 ^ 32)
    (hd : d + p.n ≤ p.forsSigLen) :
    WP isa (.block (Fors.captureSk ⟨p.n, p.len⟩)) t fun t' => Base hE t₀ t' ∧ Keep CR t t' ∧
      t'.gpr .t1 = BitVec.ofNat 64 (U + J + (K + 1)) ∧ t'.gpr .t0 = at' S (Layout.laneA (K + 1)) ∧
      t'.gpr .t5 = BitVec.ofNat 64 (K + 1) - BitVec.ofNat 64 4 ∧
      (∀ q < p.n, t'.mem (SIG + BitVec.ofNat 64 d + BitVec.ofNat 64 q) =
        (if U + J + K = idx then lb p S t.mem K q else 0) ^^^ t.mem (SIG + BitVec.ofNat 64 d + BitVec.ofNat 64 q)) ∧
      Frame [⟨SIG + BitVec.ofNat 64 d, p.n⟩] t.mem t'.mem := by
  have hn := hE.hz.n32
  have hn16 := hE.hz.n16
  have h8 := hE.hz.n8
  have hw8 : 8 * (p.n / 8) = p.n := by omega_using [h8]
  rw [captureSk_eq]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine wp_xor fun t₂ u₂ => ?_
  obtain ⟨hlt, hz0⟩ := Levels.scan_key (A := U + J) (V := idx) (i := K) (by omega_using [hUJ]) (by omega_using [hidx])
    (by omega_using [hK])
  have hv : t₂.gpr .t4 = (BitVec.ofNat 64 (U + J) + BitVec.ofNat 64 K) ^^^ BitVec.ofNat 64 idx := by
    rw [u₂.gpr, h1, h4, BitVec.ofNat_add]
  refine maskZero_ok (by decide) (by rw [hv]; exact hlt) fun t₃ o₃ e₃ => ?_
  have O₃ : Only [.t4, .t5] t t₃ := ((upd_only u₂).trans o₃).mono (by decide)
  have hb₃ : Base hE t₀ t₃ := hb.only O₃ (by decide)
  have hm : t₃.gpr .t4 = if decide (U + J + K = idx) then BitVec.allOnes 64 else 0 := by
    rw [e₃, hv]
    by_cases e : U + J + K = idx
    · rw [ite_eq_left (hz0.mpr e), decide_eq_true e]; rfl
    · rw [ite_eq_right (fun h => e (hz0.mp h)), decide_eq_false e]; rfl
  have hsrc : t₃.gpr .t0 + BitVec.ofNat 64 (⟨p.n, p.len⟩ : Layout).msgOff = at' S (Layout.laneA K + p.n + 32) := by
    rw [O₃.get _ (by decide), h0, at_add]; simp only [Layout.msgOff, Nat.add_assoc]
  have hdst : t₃.gpr .s6 = SIG + BitVec.ofNat 64 d := by rw [O₃.get _ (by decide), h6]
  refine xorWordsU_ok ⟨by decide, by decide, by decide, hm,
    by show p.n + 32 + 8 * (p.n / 8) ≤ 2048; omega_using [hn, hw8],
    by omega_using [hw8, hn],
    by rw [hsrc]; exact hE.al (by rw [laneA_eq]; omega_using [hK, hn]) (by rw [laneA_eq]; omega_using [h8]),
    ⟨by rw [hsrc, hw8]; exact hE.inScr' hb₃.wr (by rw [laneA_eq]; omega_using [hK, hn]),
      by rw [hdst, hw8]; exact hE.inSig hb₃.wr hd (by omega_using [hn16]),
      by rw [hsrc, hdst, hw8]; exact hE.dSig hd (by rw [laneA_eq, oSigTmp_eq]; omega_using [hK, hn]),
      by omega_using [hw8, hn]⟩⟩ fun t' xp => ?_
  rw [hdst, hsrc, hw8] at xp
  have hm₃ : t₃.mem = t.mem := O₃.mem
  have hb' : Base hE t₀ t' := hb₃.ofFrame xp.keep (by decide) xp.frame (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact sig_allw S SIG σ.sp hd)
  have K' : Keep CR t t' := (O₃.keep.trans xp.keep).mono (by decide)
  refine wp_addi (imm := 1) (by decide) fun t₅ u₅ => wp_addi (imm := Layout.strideA) (by decide) fun t₆ u₆ =>
    wp_sub fun t₇ u₇ => wp_subi (imm := 4) (by decide) fun t₈ u₈ => WP.block_nil ?_
  have O : Only [.t1, .t0, .t5] t' t₈ :=
    ((((upd_only u₅).trans (upd_only u₆)).trans (upd_only u₇)).trans (upd_only u₈)).mono (by simp)
  have e1 : t₆.gpr .t1 = BitVec.ofNat 64 (U + J + (K + 1)) := by
    rw [u₆.other _ (by decide), u₅.gpr, xp.keep.gpr _ (by decide), O₃.get _ (by decide), h1, ← BitVec.ofNat_add,
      Nat.add_assoc]
  have e3 : t₆.gpr .t3 = BitVec.ofNat 64 (U + J) := by
    rw [u₆.other _ (by decide), u₅.other _ (by decide), K'.gpr _ (by decide), h3]
  refine ⟨hb'.only O (by decide), (K'.trans O.keep).mono (by simp), by rw [u₈.other _ (by decide),
      u₇.other _ (by decide), e1], ?_, ?_, fun q hq => ?_, by rw [O.mem, ← hm₃]; exact xp.frame⟩
  · rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide), xp.keep.gpr _ (by decide),
      O₃.get _ (by decide), h0, at_add, laneA_eq, laneA_eq, show Layout.strideA = 128 from rfl,
      show 1024 + 128 * K + 128 = 1024 + 128 * (K + 1) by omega_using []]
  · rw [u₈.gpr, u₇.gpr, e1, e3, show U + J + (K + 1) = (U + J) + (K + 1) from rfl, BitVec.ofNat_add,
      BitVec.add_comm (BitVec.ofNat 64 (U + J)), BitVec.add_sub_cancel]
  · rw [O.mem, xp.bytes q hq, hm₃]
    by_cases e : U + J + K = idx
    · rw [ite_eq_left e, decide_eq_true e]; rfl
    · rw [ite_eq_right e, decide_eq_false e]; rfl

/-- The captures' loop with `m` of the four lanes left. -/
structure CapsI (hE : Entry p σ S SIG kp pkSeed a16 skSeed) (t₀ t t₃ : State) (U J idx d m : Nat)
    (u : State) : Prop where
  pos : 0 < m
  le : m ≤ 4
  base : Base hE t₀ u
  keep : Keep CR t₃ u
  t1 : u.gpr .t1 = BitVec.ofNat 64 (U + J + (4 - m))
  t0 : u.gpr .t0 = at' S (Layout.laneA (4 - m))
  sig : ∀ q < p.n, u.mem (SIG + BitVec.ofNat 64 d + BitVec.ofNat 64 q) =
    (if U + J ≤ idx ∧ idx < U + J + (4 - m) then lb p S t.mem (idx - (U + J)) q else 0) ^^^
      t.mem (SIG + BitVec.ofNat 64 d + BitVec.ofNat 64 q)
  fr : Frame [⟨SIG + BitVec.ofNat 64 d, p.n⟩] t.mem u.mem

/-- The four captures, from `t3 = U + J`. -/
theorem caps_ok {U J idx d : Nat} {t : State} (hb : Base hE t₀ t)
    (h7 : t.gpr .s7 = BitVec.ofNat 64 U) (h8 : t.gpr .s8 = BitVec.ofNat 64 J) (h4 : t.gpr .s4 = BitVec.ofNat 64 idx)
    (h6 : t.gpr .s6 = SIG + BitVec.ofNat 64 d) (hidx : idx < 2 ^ 32) (hUJ : U + J + 3 < 2 ^ 32)
    (hd : d + p.n ≤ p.forsSigLen) :
    WP isa (Fors.caps ⟨p.n, p.len⟩) t fun t' => Base hE t₀ t' ∧ Keep (.t3 :: CR) t t' ∧
      (∀ q < p.n, t'.mem (SIG + BitVec.ofNat 64 d + BitVec.ofNat 64 q) =
        (if U + J ≤ idx ∧ idx < U + J + 4 then lb p S t.mem (idx - (U + J)) q else 0) ^^^
          t.mem (SIG + BitVec.ofNat 64 d + BitVec.ofNat 64 q)) ∧
      Frame [⟨SIG + BitVec.ofNat 64 d, p.n⟩] t.mem t'.mem := by
  have hn := hE.hz.n32
  unfold Fors.caps
  refine WP.seq (wp_add fun t₁ u₁ => wp_mv fun t₂ u₂ =>
    wp_addi (imm := Layout.laneA 0) (by decide) fun t₃ u₃ => WP.block_nil ?_)
  have O₃ : Only [.t3, .t1, .t0] t t₃ := (((upd_only u₁).trans (upd_only u₂)).trans (upd_only u₃)).mono (by simp)
  have hb₃ : Base hE t₀ t₃ := hb.only O₃ (by decide)
  have h3 : t₃.gpr .t3 = BitVec.ofNat 64 (U + J) := by
    rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, h7, h8, ← BitVec.ofNat_add]
  -- the lanes' messages are apart from the signature
  have hlb : ∀ {m : Mem}, Frame [⟨SIG + BitVec.ofNat 64 d, p.n⟩] t.mem m → ∀ k < 4, ∀ q < p.n,
      lb p S m k q = lb p S t.mem k q := fun hf k hk q hq => by
    have := hf.bytes (R := ⟨at' S (Layout.laneA k + p.n + 32), p.n⟩) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (hE.dSig hd (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk, hn])).symm)
      (by show p.n ≤ 2 ^ 64; omega_using [hn]) (i := q) hq
    exact this
  refine wpLoop (I := CapsI hE t₀ t t₃ U J idx d) (fun m => !decide (m = 1)) (fun m => m - 1) (fun m u hu => ?_) 4
    ⟨by decide, by decide, hb₃, Keep.refl _ _,
      by rw [u₃.other _ (by decide), u₂.gpr, u₁.gpr, h7, h8, ← BitVec.ofNat_add]; rfl,
      by rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), hb.s2],
      fun q hq => by rw [ite_eq_right (by omega_using []), zero_xor8, O₃.mem],
      by rw [O₃.mem]; exact Frame.refl _ _⟩
  have hK : 4 - m < 4 := by omega_using [hu.pos]
  refine WP.mono (capK_ok hu.base hK (by rw [hu.keep.gpr _ (by decide), h3]) hu.t1 hu.t0
    (by rw [hu.keep.gpr _ (by decide), O₃.get _ (by decide), h4])
    (by rw [hu.keep.gpr _ (by decide), O₃.get _ (by decide), h6]) hidx hUJ hd) fun u' hu' => ?_
  obtain ⟨hb', hk', h1', h0', h5', hs', hf'⟩ := hu'
  have hsig : ∀ q < p.n, u'.mem (SIG + BitVec.ofNat 64 d + BitVec.ofNat 64 q) =
      (if U + J ≤ idx ∧ idx < U + J + (4 - m + 1) then lb p S t.mem (idx - (U + J)) q else 0) ^^^
        t.mem (SIG + BitVec.ofNat 64 d + BitVec.ofNat 64 q) := fun q hq => by
    rw [hs' q hq, hu.sig q hq, hlb hu.fr (4 - m) hK q hq]
    by_cases e : U + J + (4 - m) = idx
    · rw [ite_eq_left e, ite_eq_right (by omega_using [e]), ite_eq_left (by omega_using [e]), zero_xor8,
        show idx - (U + J) = 4 - m by omega_using [e]]
    · rw [ite_eq_right e, zero_xor8]
      by_cases e' : U + J ≤ idx ∧ idx < U + J + (4 - m)
      · rw [ite_eq_left e', ite_eq_left (by omega_using [e'])]
      · rw [ite_eq_right e', ite_eq_right (by omega_using [e', e])]
  have hc5 : (u'.gpr .t5 != 0) = !decide (m = 1) := by
    rw [h5', ofNat_sub_ne_zero (by omega_using []) (by decide)]
    by_cases e : m = 1
    · subst e; rfl
    · rw [decide_eq_false (show ¬ 4 - m + 1 = 4 by omega_using [hu.pos, e]), decide_eq_false e]
  refine ⟨by rw [eval_nonzero, hc5], fun hc => ?_, fun hc => ⟨by omega_using [hu.pos], ?_⟩⟩
  · have hm : m = 1 := by simpa using hc
    subst hm
    exact ⟨hb', ((O₃.keep.trans (hu.keep.trans hk'))).mono (by simp), hsig, hu.fr.trans hf'⟩
  · have hm : m ≠ 1 := by simpa using hc
    have e' : 4 - (m - 1) = 4 - m + 1 := by omega_using [hu.pos, hu.le, hm]
    exact ⟨by omega_using [hu.pos, hm], by omega_using [hu.le], hb', (hu.keep.trans hk').mono (by simp),
      by rw [e', h1'], by rw [e', h0'], by rw [e']; exact hsig, hu.fr.trans hf'⟩

/-- The lanes' type set to `FORS_TREE`. -/
theorem types_ok {t : State} (hb : Base hE t₀ t) {X : Nat} {M : Nat → List Byte}
    (hl : ∀ k < 4, LaneF p t.mem S k 6 kp 0 (X + k) (M k)) :
    WP isa (.block ((List.range 4).flatMap
        (fun k' => setField .s2 (Layout.laneA k' + (⟨p.n, p.len⟩ : Layout).adrsOff + 16) 3))) t
      fun t' => Base hE t₀ t' ∧ Keep [.t0] t t' ∧ (∀ k < 4, LaneF p t'.mem S k 3 kp 0 (X + k) (M k)) ∧
        Frame ((List.range 4).map (Levels.lR p S)) t.mem t'.mem := by
  have hn := hE.hz.n32
  refine WP.mono (wp_range_flatMap 4 (P := fun K u => Base hE t₀ u ∧ Keep [.t0] t u ∧
      (∀ k < 4, LaneF p u.mem S k (if k < K then 3 else 6) kp 0 (X + k) (M k)) ∧
      Frame ((List.range K).map (Levels.lR p S)) t.mem u.mem)
    ⟨hb, Keep.refl _ _, fun k hk => by rw [ite_eq_right (by omega_using [])]; exact hl k hk,
      by simpa using Frame.refl [] t.mem⟩
    fun K hK u ⟨hbu, hgu, hlu, hfu⟩ => ?_) fun u ⟨hbu, hgu, hlu, hfu⟩ =>
      ⟨hbu, hgu, fun k hk => by have := hlu k hk; rwa [ite_eq_left hk] at this, hfu⟩
  rw [← List.append_nil (setField _ _ _)]
  refine fieldC_ok hbu hK (o := 16) (v := 3) (by decide) fun u' hb' hg' hy' hf' => WP.block_nil
    ⟨hb', (hgu.trans hg').mono (by decide), fun k hk => ?_, ?_⟩
  · have hsub : Region.Sub ⟨at' S (Layout.laneA K + p.n + 16), 4⟩ (Levels.lR p S K) :=
      Levels.lR_sub (by decide) (by omega_using [])
    by_cases e : k = K
    · subst e
      have l := hlu k hk
      have K' := fun {o l : Nat} (h₁ : 16 ≤ o) (h₂ : o + l ≤ 2 * p.n + 32) (h : 20 ≤ o) =>
        Levels.ll_keep (o₁ := 16) (l₁ := 4) (k₂ := k) (o₂ := o) (l₂ := l) hE.hz hf' hk hk (by decide)
          (by omega_using []) h₁ h₂ (.inr (.inl (by omega_using [h])))
      rw [ite_eq_left (by omega_using [])]
      exact ⟨hy', by rw [K' (by decide) (by omega_using []) (by decide)]; exact l.f20,
        by rw [K' (by decide) (by omega_using []) (by decide)]; exact l.f24,
        by rw [K' (by decide) (by omega_using []) (by decide)]; exact l.f28,
        by rw [K' (by decide) (by omega_using [hn]) (by decide)]; exact l.msg⟩
    · have l := (hlu k hk).frame hE.hz hf' fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (lR_disj hE.hz S hk hK e).sub_right hsub
      rwa [show (if k < K + 1 then 3 else 6) = (if k < K then 3 else 6) by
        by_cases h : k < K
        · rw [ite_eq_left h, ite_eq_left (by omega_using [h])]
        · rw [ite_eq_right h, ite_eq_right (by omega_using [h, e])]]
  · rw [List.range_succ, List.map_append, List.map_singleton]
    exact Levels.frame_cat hfu (hf'.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Levels.lR_sub (by decide) (by omega_using [])⟩)

end

/-! ## The leaves to the nodes -/

/-- `(J·n + S) + oN`. -/
theorem node_addr (S : Addr) (J n : Nat) :
    BitVec.ofNat 64 J * BitVec.ofNat 64 n + S + BitVec.ofNat 64 Layout.oN = at' S (Layout.oN + J * n) := by
  rw [← BitVec.ofNat_mul, BitVec.add_comm (BitVec.ofNat 64 (J * n)) S, BitVec.add_assoc, ← BitVec.ofNat_add,
    Nat.add_comm]

section
variable {σ : State} {S SIG : Addr} {kp : Nat} {pkSeed a16 skSeed : List Byte}
  {hE : Entry p σ S SIG kp pkSeed a16 skSeed} {t₀ : State}

/-- The outputs of the four lanes to nodes `J` to `J + 3`, and `J + 4`. -/
theorem outs_ok {J : Nat} {t : State} (hb : Base hE t₀ t) (h8 : t.gpr .s8 = BitVec.ofNat 64 J)
    (hJ : J + 4 ≤ 512) :
    WP isa (.block (([.addi .t2 .s8 0] : List Instr) ++ mulN (⟨p.n, p.len⟩ : Layout).n .t2 .t3 ++
      ([.add .t2 .t2 .s2] : List Instr) ++ lea .t3 .t2 Layout.oN ++
      (List.range 4).flatMap (fun k' => copyWords .t3 ((⟨p.n, p.len⟩ : Layout).n * k') .s2
        (Layout.laneA k' + (⟨p.n, p.len⟩ : Layout).msgOff) ((⟨p.n, p.len⟩ : Layout).n / 8)) ++
      ([.addi .s8 .s8 4, .addi .t0 .s8 (-((2 ^ Fors.s p.a : Nat) : Int))] : List Instr))) t
      fun t' => Base hE t₀ t' ∧ Keep [.s8, .t0, .t2, .t3, .t6] t t' ∧
        t'.gpr .s8 = BitVec.ofNat 64 (J + 4) ∧
        t'.gpr .t0 = BitVec.ofNat 64 (J + 4) - BitVec.ofNat 64 (2 ^ Fors.s p.a) ∧
        (∀ k < 4, bytesAt t'.mem (at' S (Layout.oN + (J + k) * p.n)) p.n = Levels.la p t.mem S k 32 p.n) ∧
        Frame [⟨at' S (Layout.oN + J * p.n), 4 * p.n⟩] t.mem t'.mem := by
  have hn := hE.hz.n32
  have h8n := hE.hz.n8
  have hfS := hE.scr_fit
  have hJn : J * p.n + 4 * p.n ≤ 512 * 32 := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul hJ hn
  simp only [List.append_assoc, List.cons_append, List.nil_append, Layout.msgOff]
  refine wp_mv fun t₁ u₁ => mulN_ok hE.hz.nv (r := .t2) (tmp := .t3) (by decide) fun t₂ o₂ e₂ => ?_
  refine wp_add fun t₃ u₃ => lea_ok (Or.inr (by decide)) (by rw [oN_eq]; decide) fun t₄ o₄ e₄ => ?_
  have O₄ : Only [.t2, .t3] t t₄ := ((upd_only u₁).trans (o₂.trans ((upd_only u₃).trans o₄))).mono (by decide)
  have hb₄ : Base hE t₀ t₄ := hb.only O₄ (by decide)
  have h3 : t₄.gpr .t3 = at' S (Layout.oN + J * p.n) := by
    rw [e₄, u₃.gpr, e₂, u₃.other _ (by decide) |>.symm.trans (u₃.other _ (by decide)), o₂.get _ (by decide), u₁.gpr,
      u₁.other _ (by decide), h8, hb.s2, node_addr]
  have hm₄ : t₄.mem = t.mem := O₄.mem
  refine WP.block_append (WP.mono (wp_range_flatMap 4 (P := fun K u => Base hE t₀ u ∧ Keep [.t6] t₄ u ∧
      (∀ k < K, bytesAt u.mem (at' S (Layout.oN + (J + k) * p.n)) p.n = Levels.la p t.mem S k 32 p.n) ∧
      Frame [⟨at' S (Layout.oN + J * p.n), p.n * K⟩] t₄.mem u.mem)
    ⟨hb₄, Keep.refl _ _, fun _ h => absurd h (by omega_using []), Frame.refl _ _⟩
    fun K hK u hu => ?_) fun u hu => ?_)
  · obtain ⟨hbu, hgu, hnu, hfu⟩ := hu
    have hw8 : 8 * (p.n / 8) = p.n := by omega_using [h8n]
    have hnK : p.n * K ≤ p.n * 3 := Nat.mul_le_mul_left _ (by omega_using [hK])
    have hK8 : (p.n * K) % 8 = 0 := by rw [Nat.mul_mod, h8n, Nat.zero_mul, Nat.zero_mod]
    have eK : Layout.oN + J * p.n + p.n * K = Layout.oN + (J + K) * p.n := by
      rw [Nat.add_mul, Nat.mul_comm p.n K]; omega_using []
    have hdst : u.gpr .t3 + BitVec.ofNat 64 (p.n * K) = at' S (Layout.oN + (J + K) * p.n) := by
      rw [hgu.gpr _ (by decide), h3, at_add, eK]
    have hsrc : u.gpr .s2 + BitVec.ofNat 64 (Layout.laneA K + (p.n + 32)) = at' S (Layout.laneA K + p.n + 32) := by
      rw [hbu.s2, Nat.add_assoc]
    have hfit : Layout.oN + (J + K) * p.n + p.n ≤ 28960 := by
      rw [← eK, oN_eq]; omega_using [hnK, hJn]
    have h8j : (Layout.oN + (J + K) * p.n) % 8 = 0 := by rw [Nat.add_mod, Levels.mod8_mul h8n]; rfl
    rw [← List.append_nil (copyWords _ _ _ _ _)]
    refine copyWords_ok (by decide) (by decide) (by rw [laneA_eq]; omega_using [hK, hn, hw8])
      (by omega_using [hnK, hn, hw8])
      (by rw [hsrc]; exact hE.al (by rw [laneA_eq]; omega_using [hK, hn]) (by rw [laneA_eq]; omega_using [h8n]))
      (by rw [hdst]; exact hE.al (by omega_using [hfit]) h8j)
      ⟨by rw [hsrc, hw8]; exact hE.inScr' hbu.wr (by rw [laneA_eq]; omega_using [hK, hn]),
        by rw [hdst, hw8]; exact hE.inScr hbu.wr (by omega_using [hfit]),
        by rw [hdst, hsrc, hw8]
           exact disj_scr S (Or.inr (by rw [laneA_eq, oN_eq]; omega_using [hK, hn])) (by omega_using [hfit])
             (by rw [laneA_eq]; omega_using [hK, hn]),
        by omega_using [hw8, hn]⟩ fun u' k' fm cp => WP.block_nil ?_
    rw [hdst, hw8] at fm cp
    rw [hsrc] at cp
    refine ⟨hbu.ofFrame k' (by decide) fm (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨⟨at' S Layout.oN, 32 * Layout.nodeSlots⟩, by simp [allw], Offset.sub S (by omega_using [])
          (by rw [oN_eq, show Layout.nodeSlots = 520 from rfl]; rw [oN_eq] at hfit; omega_using [hfit])⟩),
      (hgu.trans k').mono (by decide), fun k hk => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
      · rw [bytesAt_frame fm (fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr
            have : (J + k) * p.n + p.n ≤ (J + k + 1) * p.n := by rw [Nat.succ_mul]
            have h2 : (J + k + 1) * p.n ≤ (J + K) * p.n := Nat.mul_le_mul_right _ (by omega_using [hk'])
            exact disj_scr S (Or.inl (by omega_using [this, h2])) (by omega_using [this, h2, hfit])
              (by omega_using [hfit])) (by omega_using [hn]),
          hnu k hk']
      · rw [cp, ← hm₄]
        exact bytesAt_frame hfu (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact disj_scr S (Or.inl (by rw [laneA_eq, oN_eq]; omega_using [hK, hn])) (by rw [laneA_eq]; omega_using [hK, hn])
            (by rw [oN_eq]; omega_using [hnK, hJn])) (by omega_using [hn])
    · refine (Levels.frame_cat hfu fm).sub fun r hr => ?_
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact Offset.sub S (by omega_using []) (by rw [Nat.mul_succ]; omega_using [])
      · rw [← eK]; exact Offset.sub S (by omega_using []) (by rw [Nat.mul_succ]; omega_using [])
  · obtain ⟨hbu, hgu, hnu, hfu⟩ := hu
    have hs := pow_s_le p.a
    refine wp_addi (imm := 4) (by decide) fun v₁ w₁ => wp_subi (imm := 2 ^ Fors.s p.a) (by omega_using [hs])
      fun v₂ w₂ => WP.block_nil ?_
    have O : Only [.s8, .t0] u v₂ := ((upd_only w₁).trans (upd_only w₂)).mono (by decide)
    have h8' : v₁.gpr .s8 = BitVec.ofNat 64 (J + 4) := by
      rw [w₁.gpr, hgu.gpr _ (by decide), O₄.get _ (by decide), h8, ← BitVec.ofNat_add]
    refine ⟨hbu.only O (by decide), ((O₄.keep.trans hgu).trans O.keep).mono (by decide),
      by rw [w₂.other _ (by decide), h8'], by rw [w₂.gpr, h8'], fun k hk => by rw [O.mem]; exact hnu k hk, ?_⟩
    rw [O.mem, ← hm₄, show 4 * p.n = p.n * 4 from Nat.mul_comm _ _]; exact hfu

end

/-! ## Four leaves -/

/-- What four leaves change. -/
abbrev leafW (p : Params) (S SIG : Addr) (d J : Nat) (sp : Addr) : List Region :=
  [⟨at' S Layout.oW, workUsed⟩, ⟨at' S (Layout.oN + J * p.n), 4 * p.n⟩, ⟨SIG + BitVec.ofNat 64 d, p.n⟩] ++
    (List.range 4).map (Levels.lR p S) ++ [below sp t4Stack]

/-- Parts of `scratch` below `work` that a call of `thash4` on `A` keeps. -/
theorem t4ch_lo (hz : Sz p) {S sp : Addr} (hstk : (below sp t4Stack).Disjoint ⟨S, 65536⟩) {o l : Nat}
    (h₁ : o + l ≤ 2048) (h₂ : ∀ j < 4, o + l ≤ Layout.laneA j + p.n + 32 ∨ Layout.laneA j + 2 * p.n + 32 ≤ o) :
    ∀ r ∈ t4ch p S sp, Region.Disjoint ⟨at' S o, l⟩ r := by
  have hn := hz.n32
  intro r hr
  simp only [t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl
  · exact disj_scr S (by rcases h₂ j hj with h | h <;> [exact .inl h; exact .inr (by omega_using [h])])
      (by omega_using [h₁]) (by rw [laneA_eq]; omega_using [hj, hn])
  · exact disj_scr S (.inl (by rw [oW_eq]; omega_using [h₁])) (by omega_using [h₁]) (by rw [oW_eq, workUsed_eq]; decide)
  · exact (hstk.sub_right (Offset.sub_base S (by omega_using [h₁]))).symm

/-- Parts of `scratch` above `work` that a call of `thash4` on `A` keeps. -/
theorem t4ch_hi (hz : Sz p) {S sp : Addr} (hstk : (below sp t4Stack).Disjoint ⟨S, 65536⟩) {o l : Nat}
    (h₁ : 3440 ≤ o) (h₂ : o + l ≤ 65536) : ∀ r ∈ t4ch p S sp, Region.Disjoint ⟨at' S o, l⟩ r := by
  have hn := hz.n32
  intro r hr
  simp only [t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl
  · exact disj_scr S (.inr (by rw [laneA_eq]; omega_using [hj, hn, h₁])) h₂ (by rw [laneA_eq]; omega_using [hj, hn])
  · exact disj_scr S (.inr (by rw [oW_eq, workUsed_eq]; omega_using [h₁])) h₂ (by rw [oW_eq, workUsed_eq]; decide)
  · exact (hstk.sub_right (Offset.sub_base S h₂)).symm

section
variable {σ : State} {S SIG : Addr} {kp : Nat} {pkSeed a16 skSeed : List Byte}
  {hE : Entry p σ S SIG kp pkSeed a16 skSeed} {t₀ : State}

/-- A range of the signature a call of `thash4` on `A` keeps. -/
theorem t4ch_sig (hE : Entry p σ S SIG kp pkSeed a16 skSeed) {d l : Nat} (hl : d + l ≤ p.forsSigLen) :
    ∀ r ∈ t4ch p S σ.sp, Region.Disjoint ⟨SIG + BitVec.ofNat 64 d, l⟩ r := by
  have hn := hE.hz.n32
  intro r hr
  simp only [t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl
  · exact hE.dSig hl (by rw [laneA_eq, oSigTmp_eq]; omega_using [hj, hn])
  · exact hE.dSig hl (by rw [oW_eq, workUsed_eq, oSigTmp_eq]; decide)
  · exact (hE.reg.stk_out.sub_right (Offset.sub_base SIG hl)).symm

/-- A lane's fields across a call of `thash4` on `A`. -/
theorem lane_call (hz : Sz p) {S sp : Addr} (hstk : (below sp t4Stack).Disjoint ⟨S, 65536⟩) {m m' : Mem}
    (hf : Frame (t4ch p S sp) m m') {k ty κ z x : Nat} {M M' : List Byte} (hk : k < 4)
    (hl : LaneF p m S k ty κ z x M) (hM : Levels.la p m' S k 32 p.n = M') : LaneF p m' S k ty κ z x M' := by
  have hn := hz.n32
  have e : ∀ {o : Nat}, 16 ≤ o → o ≤ 28 → Levels.la p m' S k o 4 = Levels.la p m S k o 4 := fun h₁ h₂ =>
    bytesAt_frame hf (t4ch_lo hz hstk (by rw [laneA_eq]; omega_using [hk, hn, h₂]) fun j hj => by
      rw [laneA_eq, laneA_eq]
      rcases Nat.lt_trichotomy j k with h | rfl | h
      · exact .inr (by omega_using [h, hn])
      · exact .inl (by omega_using [h₂])
      · exact .inl (by omega_using [h, hn, h₂])) (by decide)
  exact ⟨by rw [e (by decide) (by decide)]; exact hl.f16, by rw [e (by decide) (by decide)]; exact hl.f20,
    by rw [e (by decide) (by decide)]; exact hl.f24, by rw [e (by decide) (by decide)]; exact hl.f28, hM⟩

/-- What four leaves do. -/
structure LeafPost (hE : Entry p σ S SIG kp pkSeed a16 skSeed) (t₀ t t' : State) (V U J idx d : Nat) : Prop where
  base : Base hE t₀ t'
  regs : ∀ r ∈ [Reg.s4, .s5, .s6, .s7, .s9], t'.gpr r = t.gpr r
  s8 : t'.gpr .s8 = BitVec.ofNat 64 (J + 4)
  t0 : t'.gpr .t0 = BitVec.ofNat 64 (J + 4) - BitVec.ofNat 64 (2 ^ Fors.s p.a)
  nodes : ∀ k < 4, bytesAt t'.mem (at' S (Layout.oN + (J + k) * p.n)) p.n = leafv p pkSeed a16 skSeed kp (V + U + J + k)
  sk : ∀ q < p.n, t'.mem (SIG + BitVec.ofNat 64 d + BitVec.ofNat 64 q) =
    (if U + J ≤ idx ∧ idx < U + J + 4 then skv p pkSeed a16 skSeed kp (V + idx) q else 0) ^^^
      t.mem (SIG + BitVec.ofNat 64 d + BitVec.ofNat 64 q)
  frame : Frame (leafW p S SIG d J σ.sp) t.mem t'.mem

theorem pres_of {r : Reg} (h : r ∈ [Reg.s4, .s5, .s6, .s7, .s9]) : r ∈ preserved := by
  revert r; decide

/-- Four leaves `J` to `J + 3` of the subtree from `U` of the tree from `V`. -/
theorem leaf_ok (hF : Front p σ S SIG kp t₀) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name : String)
    {V U J idx d : Nat} {t : State} (hb : Base hE t₀ t)
    (h4 : t.gpr .s4 = BitVec.ofNat 64 idx) (h6 : t.gpr .s6 = SIG + BitVec.ofNat 64 d)
    (h7 : t.gpr .s7 = BitVec.ofNat 64 U) (h8 : t.gpr .s8 = BitVec.ofNat 64 J) (h9 : t.gpr .s9 = BitVec.ofNat 64 V)
    (hidx : idx < 2 ^ 32) (hX : V + U + J + 3 < 2 ^ 32) (hJ : J + 4 ≤ 512) (hdl : d + p.n ≤ p.forsSigLen) :
    WP isa (Fors.leafBody ⟨p.n, p.len⟩ p.a name t4) t (LeafPost hE t₀ t · V U J idx d) := by
  have hz := hE.hz
  have hn := hz.n32
  have fok := FamOk.of_fam7 hz.fam
  have hstk := hE.stk
  unfold Fors.leafBody
  refine WP.seq (WP.mono (lanes_ok hF hb h9 h7 h8 hX) fun t₁ ⟨hb₁, hg₁, hl₁, hf₁⟩ => ?_)
  refine WP.seq (acall_ok hF hv hd name hb₁ fun t₂ hb₂ hp₂ ho₂ hf₂ => ?_)
  have henv₁ := hb₁.env hF
  have hpk := env_pk henv₁
  have h16 := env_a16 henv₁
  have hl₂ : ∀ k < 4, LaneF p t₂.mem S k 6 kp 0 (V + U + J + k) (prf p pkSeed skSeed (fld a16 6 kp 0 (V + U + J + k))) :=
    fun k hk => lane_call hz hstk hf₂ hk (hl₁ k hk) (by
      rw [Levels.la, ho₂ k hk, laneF_msg henv₁ hk (hl₁ k hk)]
      exact fok.tw.prf _ _ _ hpk (VG.Proof.SlhDsa.fld_length h16 _ _ _ _))
  have g₂ : ∀ r ∈ [Reg.s4, .s5, .s6, .s7, .s8, .s9], t₂.gpr r = t.gpr r := fun r hr => by
    rw [hp₂ r (by revert hr; revert r; decide), hg₁.gpr r (by revert hr; revert r; decide)]
  refine WP.seq (WP.seq (WP.mono (caps_ok (U := U) (J := J) hb₂ (by rw [g₂ _ (by simp), h7]) (by rw [g₂ _ (by simp), h8])
    (by rw [g₂ _ (by simp), h4]) (by rw [g₂ _ (by simp), h6]) hidx (by omega_using [hX]) hdl)
    fun t₃ ⟨hb₃, hg₃, hs₃, hf₃⟩ => ?_))
  have hl₃ : ∀ k < 4, LaneF p t₃.mem S k 6 kp 0 (V + U + J + k) (prf p pkSeed skSeed (fld a16 6 kp 0 (V + U + J + k))) :=
    fun k hk => (hl₂ k hk).frame hz hf₃ fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (hE.dSig hdl (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk, hn])).symm
  refine WP.mono (types_ok hb₃ hl₃) fun t₄ ⟨hb₄, hg₄, hl₄, hf₄⟩ => ?_
  refine WP.seq (acall_ok hF hv hd name hb₄ fun t₅ hb₅ hp₅ ho₅ hf₅ => ?_)
  have g₅ : ∀ r ∈ [Reg.s4, .s5, .s6, .s7, .s8, .s9], t₅.gpr r = t.gpr r := fun r hr => by
    rw [hp₅ r (by revert hr; revert r; decide), hg₄.gpr r (by revert hr; revert r; decide),
      hg₃.gpr r (by revert hr; revert r; decide), g₂ r hr]
  refine WP.mono (outs_ok hb₅ (by rw [g₅ _ (by simp), h8]) hJ) fun t₆ ⟨hb₆, hg₆, h8₆, h0₆, hn₆, hf₆⟩ => ?_
  have henv₄ := hb₄.env hF
  refine ⟨hb₆, fun r hr => by rw [hg₆.gpr r (by revert hr; revert r; decide), g₅ r (by revert hr; revert r; decide)],
    h8₆, h0₆, fun k hk => ?_, fun q hq => ?_, ?_⟩
  · rw [hn₆ k hk, Levels.la, ho₅ k hk, laneF_msg henv₄ hk (hl₄ k hk)]
    exact fok.tw.F _ _ _ hpk (VG.Proof.SlhDsa.fld_length h16 _ _ _ _)
  · have kb : ∀ {m m' : Mem} {rs : List Region}, Frame rs m m' →
        (∀ r ∈ rs, Region.Disjoint ⟨SIG + BitVec.ofNat 64 d, p.n⟩ r) →
        m' (SIG + BitVec.ofNat 64 d + BitVec.ofNat 64 q) = m (SIG + BitVec.ofNat 64 d + BitVec.ofNat 64 q) :=
      fun hf hdj => byte_frame hf fun r hr => (hdj r hr).sub_left (Offset.sub_base _ (by omega_using [hq]))
    have dl : ∀ r ∈ (List.range 4).map (Levels.lR p S), Region.Disjoint ⟨SIG + BitVec.ofNat 64 d, p.n⟩ r :=
      fun r hr => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
        have := List.mem_range.mp hk
        exact hE.dSig hdl (by rw [laneA_eq, oSigTmp_eq]; omega_using [this, hn])
    have hJn : J * p.n + 4 * p.n ≤ 512 * 32 := by rw [← Nat.add_mul]; exact Nat.mul_le_mul hJ hn
    rw [kb hf₆ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact hE.dSig hdl (by rw [oN_eq, oSigTmp_eq]; omega_using [hJn])),
      kb hf₅ (t4ch_sig hE hdl), kb hf₄ dl, hs₃ q hq, kb hf₂ (t4ch_sig hE hdl), kb hf₁ dl]
    by_cases e : U + J ≤ idx ∧ idx < U + J + 4
    · rw [ite_eq_left e, ite_eq_left e]
      have hk : idx - (U + J) < 4 := by omega_using [e]
      have := (hl₂ _ hk).msg
      rw [Levels.la] at this
      rw [lb, ← bytesAt_getD t₂.mem (at' S (Layout.laneA (idx - (U + J)) + p.n + 32)) hq, this, show V + U + J + (idx - (U + J)) = V + idx by omega_using [e]]
    · rw [ite_eq_right e, ite_eq_right e]
  · have s₁ : ∀ r ∈ (List.range 4).map (Levels.lR p S), ∃ R ∈ leafW p S SIG d J σ.sp, Region.Sub r R :=
      fun r hr => ⟨r, by simp only [leafW, List.mem_append]; exact .inl (.inr hr), fun _ h => h⟩
    have s₂ : ∀ r ∈ t4ch p S σ.sp, ∃ R ∈ leafW p S SIG d J σ.sp, Region.Sub r R := fun r hr => by
      simp only [t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hr
      rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl
      · exact ⟨Levels.lR p S j, by
          simp only [leafW, List.mem_append, List.mem_map, List.mem_range]; exact .inl (.inr ⟨j, hj, rfl⟩),
          Levels.lR_sub (by decide) (by omega_using [])⟩
      · exact ⟨_, by simp [leafW], fun _ h => h⟩
      · exact ⟨_, by simp [leafW], fun _ h => h⟩
    have s₃ : ∀ r ∈ [(⟨SIG + BitVec.ofNat 64 d, p.n⟩ : Region)], ∃ R ∈ leafW p S SIG d J σ.sp, Region.Sub r R :=
      fun r hr => ⟨r, by simp only [List.mem_singleton] at hr; subst hr; simp [leafW], fun _ h => h⟩
    have s₆ : ∀ r ∈ [(⟨at' S (Layout.oN + J * p.n), 4 * p.n⟩ : Region)], ∃ R ∈ leafW p S SIG d J σ.sp,
        Region.Sub r R :=
      fun r hr => ⟨r, by simp only [List.mem_singleton] at hr; subst hr; simp [leafW], fun _ h => h⟩
    exact (((((hf₁.sub s₁).trans (hf₂.sub s₂)).trans (hf₃.sub s₃)).trans (hf₄.sub s₁)).trans (hf₅.sub s₂)).trans
      (hf₆.sub s₆)

end

/-! ## The loop of the leaves -/

/-- What the loop of a subtree's leaves changes. -/
abbrev loopW (p : Params) (S SIG : Addr) (d : Nat) (sp : Addr) : List Region :=
  [⟨at' S Layout.oW, workUsed⟩, ⟨at' S Layout.oN, 32 * Layout.nodeSlots⟩, ⟨SIG + BitVec.ofNat 64 d, p.n⟩] ++
    (List.range 4).map (Levels.lR p S) ++ [below sp t4Stack]

section
variable {σ : State} {S SIG : Addr} {kp : Nat} {pkSeed a16 skSeed : List Byte}
  {hE : Entry p σ S SIG kp pkSeed a16 skSeed} {t₀ : State}

/-- Before leaves `J` to `J + 3`, from the state `u` at the loop's start. -/
structure LI (hE : Entry p σ S SIG kp pkSeed a16 skSeed) (t₀ u : State) (V U idx d J : Nat) (w : State) : Prop where
  base : Base hE t₀ w
  regs : ∀ r ∈ [Reg.s4, .s5, .s6, .s7, .s9], w.gpr r = u.gpr r
  s8 : w.gpr .s8 = BitVec.ofNat 64 J
  nodes : ∀ i < J, bytesAt w.mem (at' S (Layout.oN + i * p.n)) p.n = leafv p pkSeed a16 skSeed kp (V + U + i)
  sk : ∀ q < p.n, w.mem (SIG + BitVec.ofNat 64 d + BitVec.ofNat 64 q) =
    (if U ≤ idx ∧ idx < U + J then skv p pkSeed a16 skSeed kp (V + idx) q else 0) ^^^
      u.mem (SIG + BitVec.ofNat 64 d + BitVec.ofNat 64 q)
  frame : Frame (loopW p S SIG d σ.sp) u.mem w.mem

theorem pow_s_dvd {a : Nat} (h : 6 ≤ a) : 2 ^ Fors.s a % 4 = 0 := by
  have := s_ge h
  rw [show 2 ^ Fors.s a = 2 ^ (Fors.s a - 2) * 4 by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add, Nat.sub_add_cancel (by omega_using [this])]]
  exact Nat.mul_mod_left _ _

/-- The loop of leaves' invariant at the measure `m` (the passes left). -/
abbrev LIm (hE : Entry p σ S SIG kp pkSeed a16 skSeed) (t₀ u : State) (V U idx d m : Nat) (w : State) : Prop :=
  1 ≤ m ∧ ∃ J, J + 4 * m = 2 ^ Fors.s p.a ∧ LI hE t₀ u V U idx d J w

/-- The loop's invariant at its entry. -/
theorem LIm.init {V U idx d : Nat} {u : State} (hb : Base hE t₀ u) (h8 : u.gpr .s8 = 0) :
    LIm hE t₀ u V U idx d (2 ^ Fors.s p.a / 4) u := by
  obtain ⟨ha6, -, -, -, -, -⟩ := hE.as.facts
  have h4d := pow_s_dvd ha6
  have hP4 : 4 ≤ 2 ^ Fors.s p.a := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (s_ge ha6); omega_using [this]
  exact ⟨by omega_using [hP4, h4d], 0, by omega_using [h4d], ⟨hb, fun _ _ => rfl, by rw [h8]; rfl,
    fun _ h => absurd h (by omega_using []), fun q hq => by rw [ite_eq_right (by omega_using []), zero_xor8],
    Frame.refl _ _⟩⟩

/-- A pass of the loop of a subtree's leaves. -/
theorem leaves_step (hF : Front p σ S SIG kp t₀) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name : String)
    {V U idx d : Nat} {u : State}
    (h4 : u.gpr .s4 = BitVec.ofNat 64 idx) (h6 : u.gpr .s6 = SIG + BitVec.ofNat 64 d)
    (h7 : u.gpr .s7 = BitVec.ofNat 64 U) (h9 : u.gpr .s9 = BitVec.ofNat 64 V)
    (hidx : idx < 2 ^ 32) (hX : V + U + 2 ^ Fors.s p.a ≤ 2 ^ 32) (hdl : d + p.n ≤ p.forsSigLen) :
    ∀ m w, LIm hE t₀ u V U idx d m w → WP isa (Fors.leafBody ⟨p.n, p.len⟩ p.a name t4) w fun w' =>
      isa.eval (.nonzero .t0) w' = some (!decide (m = 1)) ∧
      ((!decide (m = 1)) = false → LI hE t₀ u V U idx d (2 ^ Fors.s p.a) w') ∧
      ((!decide (m = 1)) = true → m - 1 < m ∧ LIm hE t₀ u V U idx d (m - 1) w') := by
  have hz := hE.hz
  have hn := hz.n32
  have hP := pow_s_le p.a
  intro m w ⟨hm, J, hJ, hI⟩
  refine WP.mono (leaf_ok hF hv hd name (V := V) (U := U) (J := J) (idx := idx) (d := d) hI.base
    (by rw [hI.regs _ (by simp), h4]) (by rw [hI.regs _ (by simp), h6]) (by rw [hI.regs _ (by simp), h7])
    hI.s8 (by rw [hI.regs _ (by simp), h9]) hidx (by omega_using [hX, hJ, hm]) (by omega_using [hJ, hm, hP]) hdl)
    fun w' P => ?_
  have hI' : LI hE t₀ u V U idx d (J + 4) w' := by
    refine ⟨P.base, fun r hr => by rw [P.regs r hr, hI.regs r hr], P.s8, fun i hi => ?_, fun q hq => ?_, ?_⟩
    · rcases Nat.lt_or_ge i J with h | h
      · rw [bytesAt_frame P.frame (fun r hr => ?_) (by omega_using [hn]), hI.nodes i h]
        have hiJ : i * p.n + p.n ≤ J * p.n := by
          have := Nat.mul_le_mul_right p.n (show i + 1 ≤ J by omega_using [h]); rwa [Nat.succ_mul] at this
        have hJn : J * p.n + 4 * p.n ≤ 512 * 32 := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul (by omega_using [hJ, hm, hP]) hn
        simp only [leafW, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
          or_false] at hr
        rcases hr with ((rfl | rfl | rfl) | ⟨k, hk, rfl⟩) | rfl
        · exact disj_scr S (.inr (by rw [oW_eq, workUsed_eq, oN_eq]; omega_using [])) (by rw [oN_eq]; omega_using [hiJ, hJn])
            (by rw [oW_eq, workUsed_eq]; decide)
        · exact disj_scr S (.inl (by omega_using [hiJ])) (by rw [oN_eq]; omega_using [hiJ, hJn])
            (by rw [oN_eq]; omega_using [hJn])
        · exact (hE.dSig hdl (by rw [oN_eq, oSigTmp_eq]; omega_using [hiJ, hJn])).symm
        · exact disj_scr S (.inr (by rw [laneA_eq, oN_eq]; omega_using [hk, hn])) (by rw [oN_eq]; omega_using [hiJ, hJn])
            (by rw [laneA_eq]; omega_using [hk, hn])
        · exact (hE.stk.sub_right (Offset.sub_base S (by rw [oN_eq]; omega_using [hiJ, hJn]))).symm
      · have := P.nodes (i - J) (by omega_using [h, hi])
        rwa [show J + (i - J) = i by omega_using [h], show V + U + J + (i - J) = V + U + i by omega_using [h]] at this
    · rw [P.sk q hq, hI.sk q hq]
      by_cases e₁ : U ≤ idx ∧ idx < U + J
      · rw [ite_eq_left e₁, ite_eq_right (by omega_using [e₁]), zero_xor8, ite_eq_left (by omega_using [e₁])]
      · rw [ite_eq_right e₁, zero_xor8]
        by_cases e₂ : U + J ≤ idx ∧ idx < U + J + 4
        · rw [ite_eq_left e₂, ite_eq_left (by omega_using [e₂])]
        · rw [ite_eq_right e₂, ite_eq_right (by omega_using [e₁, e₂]), zero_xor8]
    · refine hI.frame.trans (P.frame.sub fun r hr => ?_)
      have hJn : J * p.n + 4 * p.n ≤ 512 * 32 := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul (by omega_using [hJ, hm, hP]) hn
      simp only [leafW, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hr
      rcases hr with ((rfl | rfl | rfl) | ⟨k, hk, rfl⟩) | rfl
      · exact ⟨_, by simp [loopW], fun _ h => h⟩
      · exact ⟨⟨at' S Layout.oN, 32 * Layout.nodeSlots⟩, by simp [loopW],
          Offset.sub S (by omega_using []) (by rw [show Layout.nodeSlots = 520 from rfl]; omega_using [hJn])⟩
      · exact ⟨_, by simp [loopW], fun _ h => h⟩
      · exact ⟨_, by simp only [loopW, List.mem_append, List.mem_map, List.mem_range]; exact .inl (.inr ⟨k, hk, rfl⟩),
          fun _ h => h⟩
      · exact ⟨_, by simp [loopW], fun _ h => h⟩
  have ev := Levels.eval_nz P.t0 (by omega_using [hJ, hm, hP]) (by omega_using [hP])
  rw [show decide (J + 4 = 2 ^ Fors.s p.a) = decide (m = 1) from
    decide_eq_decide.mpr ⟨fun h => by omega_using [h, hJ], fun h => by omega_using [h, hJ]⟩] at ev
  refine ⟨ev, fun hc => ?_, fun hc => ?_⟩
  · have : m = 1 := by simpa using hc
    subst this
    rwa [show J + 4 = 2 ^ Fors.s p.a by omega_using [hJ]] at hI'
  · have : m ≠ 1 := by simpa using hc
    exact ⟨by omega_using [hm], by omega_using [hm, this], J + 4, by omega_using [hJ, hm, this], hI'⟩

/-- The loop of a subtree's leaves. -/
theorem leaves_ok (hF : Front p σ S SIG kp t₀) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name : String)
    {V U idx d : Nat} {u : State} (hb : Base hE t₀ u)
    (h4 : u.gpr .s4 = BitVec.ofNat 64 idx) (h6 : u.gpr .s6 = SIG + BitVec.ofNat 64 d)
    (h7 : u.gpr .s7 = BitVec.ofNat 64 U) (h8 : u.gpr .s8 = 0) (h9 : u.gpr .s9 = BitVec.ofNat 64 V)
    (hidx : idx < 2 ^ 32) (hX : V + U + 2 ^ Fors.s p.a ≤ 2 ^ 32) (hdl : d + p.n ≤ p.forsSigLen) :
    WP isa (.loop (Fors.leafBody ⟨p.n, p.len⟩ p.a name t4) (.nonzero .t0)) u
      (LI hE t₀ u V U idx d (2 ^ Fors.s p.a)) :=
  wpLoop (I := LIm hE t₀ u V U idx d) (fun m => !decide (m = 1)) (fun m => m - 1)
    (leaves_step hF hv hd name h4 h6 h7 h9 hidx hX hdl) (2 ^ Fors.s p.a / 4) (LIm.init hb h8)

end

end VG.Proof.SlhDsa.RISCV64.ForsSign
