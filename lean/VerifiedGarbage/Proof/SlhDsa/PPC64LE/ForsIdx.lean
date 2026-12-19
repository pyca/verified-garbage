module

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TreeBase
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Fors
public import VerifiedGarbage.Proof.X25519.PPC64LE.Instr
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Blocks
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TopIdx
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on PPC64LE: FORS's indices

`Fors.indices a k` (`Impl/SlhDsa/PPC64LE/Fors.lean`), which signing's
`forsSign` and verification's `forsPk` share, leaves at `oFidx + 8t` index
`t` of the digest at `oDigest` (`ixv`), for each `t < k`: in a loop
(`loop_ok`) of groups of `c = grp a` (`group_ok`), 4 for an even `a` and 8
for an odd one, which span `c·a/8` whole bytes; then the last `k mod c`.
Each (`index_ok`) reads the eight bytes from byte `⌊t·a/8⌋` big-endian, of
which the index's bits are in the first three (`Top.idx_be`). Only `r7` to
`r12` change (`indices_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.ForsIdx

open VG VG.PPC64LE
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (in_scr in_scr' disj_scr byte_frame readW_frame at_add)
open VG.Proof.X25519.PPC64LE (Upd Mupd wp_li wp_addi wp_subi wp_lsr wp_and eval_nonzero)
open VG.Proof.SlhDsa.PPC64LE.Blocks (wp_std wp_ldbrx)

/-- The value of index `t` from the digest's bytes in `m`. -/
abbrev ixv (m : Mem) (S : Addr) (a t : Nat) : Nat :=
  ((m (at' S (Layout.oDigest + t * a / 8))).toNat * 65536 + (m (at' S (Layout.oDigest + t * a / 8 + 1))).toNat * 256 +
    (m (at' S (Layout.oDigest + t * a / 8 + 2))).toNat) / 2 ^ (24 - t * a % 8 - a) % 2 ^ a

/-- The registers the indices keep. -/
abbrev IRegs (g : Reg) : Prop := g ≠ .r7 ∧ g ≠ .r8 ∧ g ≠ .r9 ∧ g ≠ .r10 ∧ g ≠ .r11 ∧ g ≠ .r12

/-- After the first `c` indices, from `u`. -/
structure IxInv (u : State) (S : Addr) (a c : Nat) (v : State) : Prop where
  r12 : v.gpr .r12 = BitVec.ofNat 64 (2 ^ a - 1)
  other : ∀ g, IRegs g → v.gpr g = u.gpr g
  sp : v.sp = u.sp
  rd : v.rd = u.rd
  wr : v.wr = u.wr
  idx : ∀ i < c, v.mem.readW (at' S (Layout.oFidx + 8 * i)) 64 = BitVec.ofNat 64 (ixv u.mem S a i)
  frame : Frame [⟨at' S Layout.oFidx, 8 * c⟩] u.mem v.mem

/-- The blocks of a `flatMap` over `range K` followed by `is`, one at a time. -/
theorem flatRange {f : Nat → List Instr} {P : Nat → State → Prop} {Q : State → Prop} :
    ∀ (K : Nat) {s : State} {is : List Instr}, P 0 s →
      (∀ j < K, ∀ t (is' : List Instr), P j t → (∀ t', P (j + 1) t' → WP isa (.block is') t' Q) →
        WP isa (.block (f j ++ is')) t Q) →
      (∀ t, P K t → WP isa (.block is) t Q) →
      WP isa (.block ((List.range K).flatMap f ++ is)) s Q
  | 0, _, _, h0, _, k => by simpa using k _ h0
  | K + 1, _, is, h0, hs, k => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    exact flatRange K h0 (fun j hj => hs j (by omega)) fun t ht => hs K (by omega) t is ht k

theorem ofNat_bne {x : Nat} (hx : x < 2 ^ 64) : (BitVec.ofNat 64 x != 0) = decide (x ≠ 0) := by
  by_cases h : x = 0
  · subst h; rfl
  · have e : BitVec.ofNat 64 x ≠ 0 := fun e => h (by
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
      exact this)
    simp only [bne_iff_ne, ne_eq, e, not_false_eq_true, h, decide_true]

theorem split_mul {c a e : Nat} (g j : Nat) (h : c * a = 8 * e) : (c * g + j) * a = j * a + 8 * (g * e) := by
  rw [Nat.add_mul, Nat.add_comm, Nat.mul_comm c g, Nat.mul_assoc, h, Nat.mul_left_comm]

/-- The size of a group: 4 or 8, of whole bytes. -/
theorem grp_facts (a : Nat) : 4 ≤ Impl.SlhDsa.PPC64LE.Fors.grp a ∧ Impl.SlhDsa.PPC64LE.Fors.grp a ≤ 8 ∧
    Impl.SlhDsa.PPC64LE.Fors.grp a * a = 8 * (Impl.SlhDsa.PPC64LE.Fors.grp a * a / 8) := by
  unfold Impl.SlhDsa.PPC64LE.Fors.grp; split <;> omega

/-- Index `cg + j`, with `r7 = scratch + g·e` (`c·a = 8e`) and `r11 = scratch + 8cg`. -/
theorem index_ok {u v : State} {S : Addr} {a c e g j : Nat} {is : List Instr} {Q : State → Prop}
    (ha1 : 1 ≤ a) (ha : a ≤ 14) (hce : c * a = 8 * e) (hj : j < c) (hc : c ≤ 8) (ht : c * g + j < 40)
    (hw : (⟨S, 65536⟩ : Region) ∈ u.wr) (hI : IxInv u S a (c * g + j) v)
    (h7 : v.gpr .r7 = at' S (g * e)) (h11 : v.gpr .r11 = at' S (8 * (c * g)))
    (K : ∀ v', IxInv u S a (c * g + j + 1) v' → v'.gpr .r7 = v.gpr .r7 → v'.gpr .r8 = v.gpr .r8 →
      v'.gpr .r11 = v.gpr .r11 → WP isa (.block is) v' Q) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.Fors.index a j ++ is)) v Q := by
  have eF : Layout.oFidx = 2048 := rfl
  have eD : Layout.oDigest = 1792 := rfl
  have hdiv : (c * g + j) * a / 8 = j * a / 8 + g * e := by
    rw [split_mul g j hce, Nat.add_mul_div_left _ _ (by decide)]
  have hmod : (c * g + j) * a % 8 = j * a % 8 := by rw [split_mul g j hce, Nat.add_mul_mod_self_left]
  have hta : (c * g + j) * a ≤ 40 * 14 := Nat.mul_le_mul (by omega) ha
  have hja : j * a ≤ 7 * 14 := Nat.mul_le_mul (by omega) ha
  have hq := Nat.mod_lt (j * a) (show 0 < 8 by decide)
  have hws : (⟨S, 65536⟩ : Region) ∈ v.wr := by rw [hI.wr]; exact hw
  simp only [Impl.SlhDsa.PPC64LE.Fors.index, List.cons_append, List.nil_append]
  refine wp_li (by rw [eD]; omega) fun v₁ e₁ => ?_
  refine wp_ldbrx (ea := at' S (Layout.oDigest + (c * g + j) * a / 8)) (by decide)
    (by rw [e₁.gpr, e₁.other _ (by decide), h7, at_add, hdiv, show g * e + (Layout.oDigest + j * a / 8) =
      Layout.oDigest + (j * a / 8 + g * e) by omega])
    (by rw [e₁.rd, e₁.wr]; exact in_scr' hws (by rw [eD]; omega)) fun v₂ e₂ => ?_
  refine wp_lsr (by omega) fun v₃ e₃ => wp_and fun v₄ e₄ => ?_
  have hm : v₄.mem = v.mem := by rw [e₄.mem, e₃.mem, e₂.mem, e₁.mem]
  have hkd : ∀ q, q < Layout.oFidx → v.mem (at' S q) = u.mem (at' S q) := fun q hq =>
    byte_frame hI.frame fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact disj_scr S (by omega) (by rw [eF] at hq; omega) (by rw [eF]; omega)
  have hx9 : v₄.gpr .r9 = BitVec.ofNat 64 (ixv u.mem S a (c * g + j)) := by
    rw [e₄.gpr, e₃.gpr, e₃.other .r12 (by decide), e₂.gpr, e₂.other .r12 (by decide), e₁.other .r12 (by decide),
      hI.r12, e₁.mem, Top.idx_be _ _ _ (by omega) ha1]
    simp only [ixv]
    rw [hmod, hkd _ (by rw [eD, eF]; omega), hkd _ (by rw [eD, eF]; omega), hkd _ (by rw [eD, eF]; omega)]
  have g4 : ∀ r, r ≠ .r9 → r ≠ .r10 → v₄.gpr r = v.gpr r := fun r h9 h10 => by
    rw [e₄.other _ h9, e₃.other _ h9, e₂.other _ h9, e₁.other _ h10]
  refine wp_std (a := at' S (Layout.oFidx + 8 * (c * g + j))) (by decide) ⟨by rw [eF]; omega, by rw [eF]; omega⟩
    (by rw [g4 _ (by decide) (by decide), h11, at_add,
      show 8 * (c * g) + (Layout.oFidx + 8 * j) = Layout.oFidx + 8 * (c * g + j) by omega])
    (by rw [e₄.wr, e₃.wr, e₂.wr, e₁.wr]; exact in_scr hws (by rw [eF]; omega)) fun v' m' => ?_
  have f' : Frame [⟨at' S (Layout.oFidx + 8 * (c * g + j)), 8⟩] v.mem v'.mem := by
    rw [m'.mem, hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  refine K v' ⟨by rw [m'.gpr, g4 _ (by decide) (by decide), hI.r12],
    fun r ⟨h7', h8, h9, h10, h11', h12⟩ => by rw [m'.gpr, g4 _ h9 h10, hI.other _ ⟨h7', h8, h9, h10, h11', h12⟩],
    by rw [m'.sp, e₄.sp, e₃.sp, e₂.sp, e₁.sp, hI.sp], by rw [m'.rd, e₄.rd, e₃.rd, e₂.rd, e₁.rd, hI.rd],
    by rw [m'.wr, e₄.wr, e₃.wr, e₂.wr, e₁.wr, hI.wr], fun i hi => ?_, ?_⟩
    (by rw [m'.gpr, g4 _ (by decide) (by decide)]) (by rw [m'.gpr, g4 _ (by decide) (by decide)])
    (by rw [m'.gpr, g4 _ (by decide) (by decide)])
  · by_cases e : i = c * g + j
    · subst e; rw [m'.mem, Mem.readW_writeW_self64, hx9]
    · rw [← hI.idx i (by omega)]
      exact readW_frame f' fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact disj_scr S (by omega) (by rw [eF]; omega) (by rw [eF]; omega)
  · exact (hI.frame.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by omega)⟩).trans (f'.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub S (by omega) (by omega)⟩)

/-- What holds before group `g` of `G`, `c = grp a` indices each. -/
def GInv (u : State) (S : Addr) (a G g : Nat) (v : State) : Prop :=
  IxInv u S a (Impl.SlhDsa.PPC64LE.Fors.grp a * g) v ∧
    v.gpr .r7 = at' S (g * (Impl.SlhDsa.PPC64LE.Fors.grp a * a / 8)) ∧
    v.gpr .r11 = at' S (8 * (Impl.SlhDsa.PPC64LE.Fors.grp a * g)) ∧ v.gpr .r8 = BitVec.ofNat 64 (G - g)

/-- Group `g`, and the step to the next. -/
theorem group_ok {u v : State} {S : Addr} {a g G : Nat} (ha1 : 1 ≤ a) (ha : a ≤ 14)
    (hg : g < G) (hG : Impl.SlhDsa.PPC64LE.Fors.grp a * G ≤ 40) (hw : (⟨S, 65536⟩ : Region) ∈ u.wr)
    (hI : GInv u S a G g v) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.Fors.idxGroup a)) v (GInv u S a G (g + 1)) := by
  obtain ⟨hI, h7, h11, h8⟩ := hI
  obtain ⟨hc4, hc8, hce⟩ := grp_facts a
  have hcg : Impl.SlhDsa.PPC64LE.Fors.grp a * (g + 1) ≤ Impl.SlhDsa.PPC64LE.Fors.grp a * G :=
    Nat.mul_le_mul_left _ hg
  rw [Nat.mul_succ] at hcg
  have he : Impl.SlhDsa.PPC64LE.Fors.grp a * a / 8 < 2 ^ 15 := by
    have := Nat.mul_le_mul hc8 ha; omega
  unfold Impl.SlhDsa.PPC64LE.Fors.idxGroup
  refine flatRange (P := fun j w => IxInv u S a (Impl.SlhDsa.PPC64LE.Fors.grp a * g + j) w ∧
      w.gpr .r7 = v.gpr .r7 ∧ w.gpr .r8 = v.gpr .r8 ∧ w.gpr .r11 = v.gpr .r11) _ ⟨hI, rfl, rfl, rfl⟩
    (fun j hj w is' ⟨hJ, j7, j8, j11⟩ K => index_ok ha1 ha hce hj hc8 (by omega) hw hJ (by rw [j7, h7])
      (by rw [j11, h11]) fun w' hJ' e7 e8 e11 => K w' ⟨hJ', by rw [e7, j7], by rw [e8, j8], by rw [e11, j11]⟩)
    fun w ⟨hJ, j7, j8, j11⟩ => ?_
  refine wp_addi (by decide) he fun w₁ e₁ => wp_addi (by decide) (by omega) fun w₂ e₂ =>
    wp_subi (by decide) (by decide) fun w₃ e₃ => WP.block_nil ⟨⟨?_, fun r ⟨h7', h8', h9, h10, h11', h12⟩ => ?_,
      by rw [e₃.sp, e₂.sp, e₁.sp, hJ.sp], by rw [e₃.rd, e₂.rd, e₁.rd, hJ.rd], by rw [e₃.wr, e₂.wr, e₁.wr, hJ.wr],
      ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [e₃.other _ (by decide), e₂.other _ (by decide), e₁.other _ (by decide), hJ.r12]
  · rw [e₃.other _ h8', e₂.other _ h11', e₁.other _ h7', hJ.other _ ⟨h7', h8', h9, h10, h11', h12⟩]
  · have hm : w₃.mem = w.mem := by rw [e₃.mem, e₂.mem, e₁.mem]
    rw [hm, Nat.mul_succ]; exact hJ.idx
  · have hm : w₃.mem = w.mem := by rw [e₃.mem, e₂.mem, e₁.mem]
    rw [hm, Nat.mul_succ]; exact hJ.frame
  · rw [e₃.other _ (by decide), e₂.other _ (by decide), e₁.gpr, j7, h7, at_add, Nat.succ_mul]
  · rw [e₃.other _ (by decide), e₂.gpr, e₁.other _ (by decide), j11, h11, at_add, Nat.mul_succ, Nat.mul_add]
  · rw [e₃.gpr, e₂.other _ (by decide), e₁.other _ (by decide), j8, h8]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

/-- The loop over the `G` groups. -/
theorem loop_ok {u v : State} {S : Addr} {a G : Nat} (ha1 : 1 ≤ a) (ha : a ≤ 14)
    (hG1 : 1 ≤ G) (hG : Impl.SlhDsa.PPC64LE.Fors.grp a * G ≤ 40) (hw : (⟨S, 65536⟩ : Region) ∈ u.wr)
    (hI : GInv u S a G 0 v) :
    WP isa (.loop (.block (Impl.SlhDsa.PPC64LE.Fors.idxGroup a)) (.nonzero .d .r8)) v (GInv u S a G G) := by
  have hGG : G ≤ Impl.SlhDsa.PPC64LE.Fors.grp a * G := Nat.le_mul_of_pos_left _ (by have := grp_facts a; omega)
  refine WP.loop (M := isa) (Q := GInv u S a G G)
    (fun (m : Nat) (t : State) => ∃ g, m = G - g ∧ g + 1 ≤ G ∧ GInv u S a G g t) ?_ G v ⟨0, rfl, hG1, hI⟩
  rintro m t ⟨g, rfl, hg, hIg⟩
  refine WP.mono (group_ok ha1 ha hg hG hw hIg) fun t' h1 => ?_
  have ev : isa.eval (.nonzero .d .r8) t' = some (decide (G - (g + 1) ≠ 0)) := by
    rw [eval_nonzero, h1.2.2.2, ofNat_bne (by omega)]
  by_cases e : g + 1 = G
  · exact Or.inl ⟨by rw [ev]; simp [e], e ▸ h1⟩
  · exact Or.inr ⟨by rw [ev]; simp; omega, _, by omega, g + 1, rfl, by omega, h1⟩

/-- `Fors.indices a k`: index `t` of the digest to `oFidx + 8t` for each `t < k`. -/
theorem indices_ok {u : State} {S : Addr} {a k : Nat} (ha1 : 1 ≤ a) (ha : a ≤ 14)
    (hk8 : 8 ≤ k) (hk : k ≤ 40) (h19 : u.gpr .r19 = S) (hw : (⟨S, 65536⟩ : Region) ∈ u.wr) :
    WP isa (Impl.SlhDsa.PPC64LE.Fors.indices a k) u (IxInv u S a k) := by
  obtain ⟨hc4, hc8, hce⟩ := grp_facts a
  have h2a : 2 ^ a - 1 < 2 ^ 15 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) ha; omega
  have hdm := Nat.div_add_mod k (Impl.SlhDsa.PPC64LE.Fors.grp a)
  have hml := Nat.mod_lt k (show 0 < Impl.SlhDsa.PPC64LE.Fors.grp a by omega)
  have hG1 : 1 ≤ k / Impl.SlhDsa.PPC64LE.Fors.grp a := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hGk : k / Impl.SlhDsa.PPC64LE.Fors.grp a ≤ k := Nat.div_le_self _ _
  unfold Impl.SlhDsa.PPC64LE.Fors.indices Impl.SlhDsa.PPC64LE.Thash4.mov
  refine WP.seq (wp_addi (by decide) (by decide) fun v₁ e₁ => wp_addi (by decide) (by decide) fun v₂ e₂ =>
    wp_li (by omega) fun v₃ e₃ => wp_li h2a fun v₄ e₄ => WP.block_nil
      (WP.seq (WP.mono (loop_ok (G := k / Impl.SlhDsa.PPC64LE.Fors.grp a) ha1 ha hG1 (by omega) hw ?_)
        fun w hJ => ?_)))
  · refine ⟨⟨e₄.gpr, fun r ⟨h7, h8, _, _, h11, h12⟩ => by rw [e₄.other _ h12, e₃.other _ h8, e₂.other _ h11,
        e₁.other _ h7], by rw [e₄.sp, e₃.sp, e₂.sp, e₁.sp], by rw [e₄.rd, e₃.rd, e₂.rd, e₁.rd],
        by rw [e₄.wr, e₃.wr, e₂.wr, e₁.wr], fun i hi => absurd hi (by omega),
        by rw [e₄.mem, e₃.mem, e₂.mem, e₁.mem]; exact Frame.refl _ _⟩, ?_, ?_, ?_⟩
    · rw [e₄.other _ (by decide), e₃.other _ (by decide), e₂.other _ (by decide), e₁.gpr, h19, Nat.zero_mul]
    · rw [e₄.other _ (by decide), e₃.other _ (by decide), e₂.gpr, e₁.other _ (by decide), h19, Nat.mul_zero,
        Nat.mul_zero]
    · rw [e₄.other _ (by decide), e₃.gpr, Nat.sub_zero]
  obtain ⟨hI, h7, h11, -⟩ := hJ
  rw [← List.append_nil ((List.range (k % Impl.SlhDsa.PPC64LE.Fors.grp a)).flatMap _)]
  refine flatRange (P := fun j w => IxInv u S a (Impl.SlhDsa.PPC64LE.Fors.grp a *
      (k / Impl.SlhDsa.PPC64LE.Fors.grp a) + j) w ∧
      w.gpr .r7 = at' S (k / Impl.SlhDsa.PPC64LE.Fors.grp a * (Impl.SlhDsa.PPC64LE.Fors.grp a * a / 8)) ∧
      w.gpr .r11 = at' S (8 * (Impl.SlhDsa.PPC64LE.Fors.grp a * (k / Impl.SlhDsa.PPC64LE.Fors.grp a))))
    _ ⟨hI, h7, h11⟩
    (fun j hj w is' ⟨hJ, j7, j11⟩ K => index_ok ha1 ha hce (by omega) hc8 (by omega) hw hJ j7 j11
      fun w' hJ' e7 _ e11 => K w' ⟨hJ', by rw [e7, j7], by rw [e11, j11]⟩) fun w ⟨hJ, _, _⟩ => WP.block_nil ?_
  rw [hdm] at hJ; exact hJ

end VG.Proof.SlhDsa.PPC64LE.ForsIdx
