module

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Blocks
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Contracts
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Shake
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on PPC64LE: the blocks the functions share

What the straight-line pieces of `Impl/SlhDsa/PPC64LE/` (`Layout.lean`,
`Shake.lean`) do that `Blocks.lean` does not say, as weakest preconditions
over the instruction rules of `Proof/X25519/PPC64LE/Instr.lean`: each states
the registers it may change (`Only`, or `Keep` when it writes memory), the
bytes it writes (`bytesAt`) and the ranges it writes in (`Frame`).

* constants and addresses: `movV_ok`, `lea_ok`;
* zeroing of doublewords: `zeroLoop_ok`;
* saving and restoring registers and the return address: `saveRegsAt_ok`,
  which saves the link register as the function was entered (`mflr`
  first), and `restoreRegsAt_ok`, which restores it (`mtlr`) before the
  registers.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE

open VG VG.PPC64LE
open VG.Proof.X25519.PPC64LE (Upd Mupd Rest WP.cons wp_add wp_li wp_ori wp_lsl wp_addi wp_subi)
open VG.Proof.SlhDsa.PPC64LE.Blocks (wp_ld wp_std wp_oris ofNat_add' inRegions_off frame_writeW)
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE

/-- `s'` is `s` but for the registers `rs` and the link register: the
memory, regions and stack pointer kept. -/
structure Only (rs : List Reg) (s s' : State) : Prop where
  gpr : ∀ r, r ∉ rs → s'.gpr r = s.gpr r
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp

/-- `s'` is `s` but for the registers `rs`, the link register and the
memory. -/
abbrev Keep (rs : List Reg) (s s' : State) : Prop := Rest rs s s'

namespace Only

theorem refl (rs : List Reg) (s : State) : Only rs s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem trans {rs : List Reg} {s₁ s₂ s₃ : State} (h₁ : Only rs s₁ s₂) (h₂ : Only rs s₂ s₃) : Only rs s₁ s₃ :=
  ⟨fun r h => (h₂.gpr r h).trans (h₁.gpr r h), h₂.mem.trans h₁.mem, h₂.rd.trans h₁.rd, h₂.wr.trans h₁.wr,
    h₂.sp.trans h₁.sp⟩

theorem mono {rs rs' : List Reg} {s s' : State} (h : Only rs s s') (hs : ∀ r ∈ rs, r ∈ rs') : Only rs' s s' :=
  ⟨fun r hr => h.gpr r fun h' => hr (hs r h'), h.mem, h.rd, h.wr, h.sp⟩

theorem get {rs : List Reg} {s s' : State} (h : Only rs s s') (r : Reg) (hr : r ∉ rs) : s'.gpr r = s.gpr r :=
  h.gpr r hr

theorem keep {rs : List Reg} {s s' : State} (h : Only rs s s') : Keep rs s s' := ⟨h.gpr, h.rd, h.wr, h.sp⟩

theorem ofUpd {s s' : State} {d : Reg} {v : BitVec 64} (h : Upd s s' d v) : Only [d] s s' :=
  ⟨fun r hr => h.other r fun e => hr (e ▸ List.mem_singleton_self _), h.mem, h.rd, h.wr, h.sp⟩

end Only

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-! ## Constants and addresses -/

theorem oris_ofNat {u : Nat} (hu : u < 2 ^ 32) :
    BitVec.ofNat 64 0 ||| (BitVec.ofNat 16 (u / 65536)).setWidth 64 <<< 16 = BitVec.ofNat 64 (u / 65536 * 65536) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.zero_mod, Nat.zero_or]
  rw [Nat.mod_eq_of_lt (show u / 65536 < 2 ^ 16 by omega_using [hu]),
    Nat.mod_eq_of_lt (show u / 65536 < 2 ^ 64 by omega_using [hu]),
    Nat.mod_eq_of_lt (show u / 65536 * 2 ^ 16 < 2 ^ 64 by omega_using [hu])]

theorem ori_low {u : Nat} (hu : u < 2 ^ 32) :
    BitVec.ofNat 64 (u / 65536 * 65536) ||| (BitVec.ofNat 16 u).setWidth 64 = BitVec.ofNat 64 u := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show u / 65536 * 65536 < 2 ^ 64 by omega_using [hu]),
    Nat.mod_eq_of_lt (show u % 2 ^ 16 < 2 ^ 64 by omega_using []),
    Nat.mod_eq_of_lt (show u < 2 ^ 64 by omega_using [hu]),
    show u / 65536 * 65536 = 2 ^ 16 * (u / 65536) by omega_using [],
    ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
  omega_using []

/-- `movV d v`: `d ← v`, for `v < 2³²`. -/
theorem movV_ok {d : Reg} {v : Nat} (hv : v < 2 ^ 32)
    (k : ∀ s', Only [d] s s' → s'.gpr d = BitVec.ofNat 64 v → WP isa (.block is) s' Q) :
    WP isa (.block (movV d v ++ is)) s Q := by
  unfold movV
  split
  · rename_i h
    simp only [List.cons_append, List.nil_append]
    exact wp_li h fun s₁ u₁ => k s₁ (Only.ofUpd u₁) u₁.gpr
  · simp only [List.cons_append, List.nil_append]
    refine wp_li (by decide) fun s₁ u₁ => wp_oris fun s₂ u₂ => wp_ori fun s₃ u₃ =>
      k s₃ ((Only.ofUpd u₁).trans ((Only.ofUpd u₂).trans (Only.ofUpd u₃)) |>.mono (by simp)) ?_
    rw [u₃.gpr, u₂.gpr, u₁.gpr, oris_ofNat hv, ori_low hv]

/-- `lea d b off`: `d ← b + off` (`d ≠ b` if `off ≥ 2¹⁵`), for `off < 2³²`. -/
theorem lea_ok {d b : Reg} {off : Nat} (hb : b ≠ .r0) (hd : off < 2 ^ 15 ∨ d ≠ b) (hoff : off < 2 ^ 32)
    (k : ∀ s', Only [d] s s' → s'.gpr d = s.gpr b + BitVec.ofNat 64 off → WP isa (.block is) s' Q) :
    WP isa (.block (lea d b off ++ is)) s Q := by
  unfold lea
  split
  · rename_i h
    simp only [List.cons_append, List.nil_append]
    exact VG.Proof.X25519.PPC64LE.wp_addi hb h fun s₁ u₁ => k s₁ (Only.ofUpd u₁) u₁.gpr
  · rename_i h
    have hdb : d ≠ b := hd.resolve_left h
    rw [List.append_assoc]
    refine movV_ok hoff fun s₁ h₁ e₁ => wp_add fun s₂ u₂ => k s₂ ((h₁.trans (Only.ofUpd u₂)).mono (by simp)) ?_
    rw [u₂.gpr, h₁.get b (by simpa using hdb.symm), e₁]

/-! ## Zeroing -/

theorem ofNat64_bne {x : Nat} (hx : x < 2 ^ 64) : (BitVec.ofNat 64 x != 0) = decide (x ≠ 0) := by
  by_cases h : x = 0
  · subst h; rfl
  · have e : BitVec.ofNat 64 x ≠ 0 := fun e => h (by
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
      exact this)
    simp only [bne_iff_ne, ne_eq, e, not_false_eq_true, h, decide_true]

/-- `zeroLoop t w`: the `8w` bytes at `t` zeroed; only `r7` to `r9` change. -/
theorem zeroLoop_ok {t : Reg} {w : Nat} (ht : t ≠ .r0 ∧ t ≠ .r7 ∧ t ≠ .r8) (hw1 : 1 ≤ w) (hw : 8 * w ≤ 32768)
    (hout : InRegions s.wr (s.gpr t) (8 * w)) :
    WP isa (zeroLoop t w) s fun s' => Keep [.r7, .r8, .r9] s s' ∧ Frame [⟨s.gpr t, 8 * w⟩] s.mem s'.mem ∧
      bytesAt s'.mem (s.gpr t) (8 * w) = List.replicate (8 * w) 0 := by
  obtain ⟨B, hB⟩ : ∃ B, B = s.gpr t := ⟨_, rfl⟩
  rw [← hB] at hout ⊢
  -- after `q` of the stores
  let J : Nat → State → Prop := fun q st => Keep [.r7, .r8, .r9] s st ∧ st.gpr .r7 = 0 ∧
    st.gpr .r9 = B + BitVec.ofNat 64 (8 * q) ∧ st.gpr .r8 = BitVec.ofNat 64 (w - q) ∧
    Frame [⟨B, 8 * w⟩] s.mem st.mem ∧ ∀ j < 8 * q, st.mem (B + BitVec.ofNat 64 j) = 0
  have step : ∀ q, q < w → ∀ st, J q st →
      WP isa (.block [.store .d .r7 .r9 0, .addi .r9 .r9 8, .subi .r8 .r8 1]) st (J (q + 1)) := by
    intro q hq st ⟨k₁, z₁, a₁, c₁, f₁, b₁⟩
    refine wp_std (a := B + BitVec.ofNat 64 (8 * q)) (by decide) ⟨by decide, by decide⟩
      (by rw [a₁, BitVec.add_zero]) (by rw [k₁.wr]; exact inRegions_off hout (by omega_using [hq]))
      fun s₁ m₁ => wp_addi (by decide) (by decide) fun s₂ u₂ => wp_subi (by decide) (by decide) fun s₃ u₃ =>
        WP.block_nil ⟨((k₁.trans (m₁.rest _)).trans (u₂.rest (by decide))).trans (u₃.rest (by decide)), ?_, ?_,
          ?_, ?_, ?_⟩
    · rw [u₃.other _ (by decide), u₂.other _ (by decide), m₁.gpr, z₁]
    · rw [u₃.other _ (by decide), u₂.gpr, m₁.gpr, a₁, ofNat_add', show 8 * q + 8 = 8 * (q + 1) by omega_using []]
    · rw [u₃.gpr, u₂.other _ (by decide), m₁.gpr, c₁]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega_using [hq, hw]
    · rw [u₃.mem, u₂.mem, m₁.mem]
      exact f₁.writeW (List.mem_singleton_self _) _
        (Offset.contains_base _ (by omega_using [hq]) (by omega_using [hq, hw]))
    · intro j hj
      rw [u₃.mem, u₂.mem, m₁.mem, z₁]
      by_cases hj' : j < 8 * q
      · have fw : Frame [⟨B + BitVec.ofNat 64 (8 * q), 8⟩] st.mem
            (st.mem.writeW (B + BitVec.ofNat 64 (8 * q)) (0 : BitVec 64)) :=
          (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
        rw [fw _ fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact Offset.disjoint B (d := j) (n := 1) (e := 8 * q) (k := 8) (.inl (by omega_using [hj'])) (by omega_using [hj', hq, hw])
            (by omega_using [hq, hw]) _ (by simp [Region.Contains])]
        exact b₁ j hj'
      · rw [show B + BitVec.ofNat 64 j = B + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 (j - 8 * q) by
            rw [ofNat_add', show 8 * q + (j - 8 * q) = j by omega_using [hj']],
          Blocks.writeW64_in _ _ _ (by omega_using [hj, hj'])]
        simp
  unfold zeroLoop
  refine WP.seq (wp_li (by decide) fun s₁ u₁ => wp_li (by omega_using [hw]) fun s₂ u₂ =>
    wp_addi ht.1 (by decide) fun s₃ u₃ => WP.block_nil ?_)
  have J0 : J 0 s₃ := ⟨((u₁.rest (by decide)).trans (u₂.rest (by decide))).trans (u₃.rest (by decide)),
    by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr]; rfl,
    by rw [u₃.gpr, u₂.other _ ht.2.2, u₁.other _ ht.2.1, ← hB],
    by rw [u₃.other _ (by decide), u₂.gpr]; rfl,
    by rw [u₃.mem, u₂.mem, u₁.mem]; exact Frame.refl _ _, fun j hj => absurd hj (by omega_using [])⟩
  · refine WP.mono (WP.loop (M := isa) (Q := J w)
      (fun (m : Nat) (st : State) => ∃ q, m = w - q ∧ q + 1 ≤ w ∧ J q st) ?_ w s₃ ⟨0, rfl, hw1, J0⟩)
      fun s' ⟨k', _, _, _, f', b'⟩ => ⟨k', f', ?_⟩
    · rintro m st ⟨q, rfl, hq, hJ⟩
      refine WP.mono (step q (by omega_using [hq]) st hJ) fun st' h' => ?_
      have ev : isa.eval (.nonzero .d .r8) st' = some (decide (w - (q + 1) ≠ 0)) := by
        rw [VG.Proof.X25519.PPC64LE.eval_nonzero, h'.2.2.2.1, ofNat64_bne (by omega_using [hw])]
      by_cases e : q + 1 = w
      · exact Or.inl ⟨by rw [ev]; simp [e], e ▸ h'⟩
      · exact Or.inr ⟨by rw [ev]; simp; omega_using [hq, e], _, by omega_using [hq, e], q + 1, rfl,
          by omega_using [hq, e], h'⟩
    · apply List.ext_getElem (by simp [bytesAt])
      intro j h₁ _
      simp only [bytesAt, List.length_map, List.length_range] at h₁
      simp only [bytesAt, List.getElem_map, List.getElem_range, List.getElem_replicate]
      exact b' j h₁

end

/-! ## Saving and restoring registers and the return address -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem zipIdx_map_eq {β : Type} (rs : List Reg) (f : Reg → Nat → β) :
    rs.zipIdx.map (fun p => f p.1 p.2) = (List.range rs.length).map fun i => f (rs.getD i .r0) i := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.length_map, List.length_zipIdx] at h₁
  simp [List.getElem_zipIdx, List.getD_eq_getElem?_getD, h₁]

/-- `saveRegsAt o b rs`: the link register, as `s` has it, to the doubleword
at `b + o + 8·|rs|`, and register `rs[i]` to the one at `b + o + 8i`;
`r0` changes. -/
theorem saveRegsAt_ok {o : Nat} {b : Reg} {rs : List Reg} (hb : b ≠ .r0)
    (ho : o % 8 = 0 ∧ o + 8 * (rs.length + 1) ≤ 32768) (hr0 : .r0 ∉ rs)
    (hout : InRegions s.wr (s.gpr b + BitVec.ofNat 64 o) (8 * (rs.length + 1)))
    (k : ∀ s', Keep [.r0] s s' →
      s'.mem.readW (s.gpr b + BitVec.ofNat 64 (o + 8 * rs.length)) 64 = s.lr →
      (∀ i (h : i < rs.length), s'.mem.readW (s.gpr b + BitVec.ofNat 64 (o + 8 * i)) 64 = s.gpr rs[i]) →
      Frame [⟨s.gpr b + BitVec.ofNat 64 o, 8 * (rs.length + 1)⟩] s.mem s'.mem → WP isa (.block is) s' Q) :
    WP isa (.block (saveRegsAt o b rs ++ is)) s Q := by
  have e : saveRegsAt o b rs = [.mflr .r0, .store .d .r0 b (o + 8 * rs.length)] ++
      (List.range rs.length).map fun i => .store .d (rs.getD i .r0) b (o + 8 * i) := by
    rw [saveRegsAt, zipIdx_map_eq rs fun r i => Instr.store .d r b (o + 8 * i)]
  rw [e]
  simp only [List.cons_append, List.append_assoc]
  refine WP.cons exec_mflr ?_
  have u₀ := Upd.write s .r0 s.lr
  refine wp_std (a := s.gpr b + BitVec.ofNat 64 (o + 8 * rs.length)) hb ⟨by omega_using [ho], by omega_using [ho]⟩
    (by rw [u₀.other _ hb]) (by rw [u₀.wr, ← ofNat_add']; exact inRegions_off hout (by omega_using []))
    fun s₁ m₁ => ?_
  have hLR : s₁.mem.readW (s.gpr b + BitVec.ofNat 64 (o + 8 * rs.length)) 64 = s.lr := by
    rw [m₁.mem, u₀.gpr]; exact Mem.readW_writeW_self64 _ _ _
  have g₁ : ∀ r, r ≠ .r0 → s₁.gpr r = s.gpr r := fun r h => by rw [m₁.gpr, u₀.other _ h]
  have k₁ : Keep [.r0] s s₁ := ⟨fun r h => g₁ r (by simpa using h), by rw [m₁.rd, u₀.rd], by rw [m₁.wr, u₀.wr],
    by rw [m₁.sp, u₀.sp]⟩
  have f₁ : Frame [⟨s.gpr b + BitVec.ofNat 64 o, 8 * (rs.length + 1)⟩] s.mem s₁.mem := by
    rw [m₁.mem, u₀.mem]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _
      (by rw [← ofNat_add']; exact Offset.contains_base _ (by omega_using []) (by omega_using [ho]))
  have h : ∀ q ≤ rs.length, ∀ {rest : List Instr},
      (∀ st, Keep [.r0] s st → (∀ r, r ≠ .r0 → st.gpr r = s.gpr r) →
        st.mem.readW (s.gpr b + BitVec.ofNat 64 (o + 8 * rs.length)) 64 = s.lr →
        (∀ i < q, st.mem.readW (s.gpr b + BitVec.ofNat 64 (o + 8 * i)) 64 = s.gpr (rs.getD i .r0)) →
        Frame [⟨s.gpr b + BitVec.ofNat 64 o, 8 * (rs.length + 1)⟩] s.mem st.mem → WP isa (.block rest) st Q) →
      WP isa (.block ((List.range q).map (fun i => .store .d (rs.getD i .r0) b (o + 8 * i)) ++ rest)) s₁ Q := by
    intro q
    induction q with
    | zero => intro _ rest k'; exact k' s₁ k₁ g₁ hLR (fun i hi => absurd hi (by omega_using [])) f₁
    | succ q ih =>
      intro hq rest k'
      rw [List.range_succ, List.map_append, List.append_assoc]
      refine ih (by omega_using [hq]) fun st kt gt lt zt ft => ?_
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      have hrq : rs.getD q .r0 ≠ .r0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega_using [hq]), Option.getD_some]
        exact fun e => hr0 (e ▸ List.getElem_mem _)
      refine wp_std (a := s.gpr b + BitVec.ofNat 64 (o + 8 * q)) hb ⟨by omega_using [ho, hq], by omega_using [ho]⟩
        (by rw [gt _ hb]) (by rw [kt.wr, ← ofNat_add']; exact inRegions_off hout (by omega_using [hq]))
        fun st' m₂ => k' st' (kt.trans (m₂.rest [.r0])) (fun r h => by rw [m₂.gpr, gt r h]) ?_ (fun i hi => ?_) ?_
      · rw [m₂.mem, Mem.readW_writeW_sep (Offset.sep _ (by omega_using [ho, hq]) (by omega_using [ho, hq])
          (by omega_using [ho, hq])) (by decide)]
        exact lt
      · rw [m₂.mem, gt _ hrq]
        by_cases e : i = q
        · subst e; exact Mem.readW_writeW_self64 _ _ _
        · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega_using [e, hi]) (by omega_using [ho, hq, hi])
            (by omega_using [ho, hq])) (by decide)]
          exact zt i (by omega_using [hi, e])
      · rw [m₂.mem, ← ofNat_add']
        exact ft.writeW (List.mem_singleton_self _) _
          (Offset.contains_base _ (by omega_using [hq]) (by omega_using [hq, ho]))
  exact h _ (Nat.le_refl _) fun st kt _ lt zt ft => k st kt lt (fun i hi => by
    rw [zt i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]) ft

/-- A load that also keeps the link register. -/
theorem wp_ldL {t n : Reg} {off : Nat} {a : Addr} (hn : n ≠ .r0) (ho : off < 2 ^ 15 ∧ off % 4 = 0)
    (ha : s.gpr n + BitVec.ofNat 64 off = a) (hin : InRegions (s.rd ++ s.wr) a 8)
    (k : ∀ s', Upd s s' t (s.mem.readW a 64) → s'.lr = s.lr → WP isa (.block is) s' Q) :
    WP isa (.block (.load .d t n off :: is)) s Q := by
  subst ha
  exact WP.cons (exec_load_d hn ho hin) (k _ (Upd.write _ _ _) rfl)

/-- Loads of the registers `L.map (·.1)`, none `r19`, from `r19 + o + 8i`. -/
theorem loads_ok {o : Nat} :
    ∀ (L : List (Reg × Nat)) {st : State} {rest : List Instr}, (∀ p ∈ L, p.1 ≠ .r19) → (L.map (·.1)).Nodup →
      (∀ p ∈ L, (o + 8 * p.2) % 4 = 0 ∧ o + 8 * p.2 < 2 ^ 15 ∧
        InRegions (st.rd ++ st.wr) (st.gpr .r19 + BitVec.ofNat 64 (o + 8 * p.2)) 8) →
      (∀ st', Only (L.map (·.1)) st st' → st'.lr = st.lr →
        (∀ p ∈ L, st'.gpr p.1 = st.mem.readW (st.gpr .r19 + BitVec.ofNat 64 (o + 8 * p.2)) 64) →
        WP isa (.block rest) st' Q) →
      WP isa (.block (L.map (fun p => .load .d p.1 .r19 (o + 8 * p.2)) ++ rest)) st Q
  | [], st, rest, _, _, _, k => k st (Only.refl _ _) rfl fun p hp => absurd hp List.not_mem_nil
  | q :: L, st, rest, h19, hnd, hb, k => by
    simp only [List.map_cons, List.cons_append]
    have hq := hb q List.mem_cons_self
    have hq19 := h19 q List.mem_cons_self
    simp only [List.map_cons, List.nodup_cons] at hnd
    refine wp_ldL (a := st.gpr .r19 + BitVec.ofNat 64 (o + 8 * q.2)) (by decide) ⟨hq.2.1, hq.1⟩ rfl hq.2.2
      fun s₁ u₁ l₁ => ?_
    have g₁ : s₁.gpr .r19 = st.gpr .r19 := u₁.other .r19 (Ne.symm hq19)
    refine loads_ok L (fun p hp => h19 p (List.mem_cons_of_mem _ hp)) hnd.2 (fun p hp => by
        rw [u₁.rd, u₁.wr, g₁]; exact hb p (List.mem_cons_of_mem _ hp)) fun st' o' l' v' => k st' ?_ (l'.trans l₁) ?_
    · exact ((Only.ofUpd u₁).mono fun r hr => by
        rw [List.mem_singleton.mp hr]; exact List.mem_cons_self).trans (o'.mono fun r hr => List.mem_cons_of_mem _ hr)
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · rw [o'.get _ hnd.1, u₁.gpr]
      · rw [v' p hp, u₁.mem, g₁]

theorem nodup_fst {l : List (Reg × Nat)} (h : (l.map (·.1)).Nodup) (P : Reg × Nat → Bool) :
    ((l.filter P).map (·.1)).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases hp : P a
    · simp only [List.filter_cons, hp, ite_true, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => h.1 ?_, ih h.2⟩
      obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
      exact List.mem_map.mpr ⟨b, (List.mem_filter.mp hb).1, e⟩
    · simp only [List.filter_cons, hp]; exact ih h.2

/-- `restoreRegsAt o rs`: the link register from the doubleword at
`r19 + o + 8·|rs|`, then register `rs[i]` from the one at `r19 + o + 8i`,
for distinct `rs` (`r19` last), through `r0`. -/
theorem restoreRegsAt_ok {o : Nat} {rs : List Reg} (hnd : rs.Nodup)
    (ho : o % 8 = 0 ∧ o + 8 * (rs.length + 1) ≤ 32768)
    (hin : InRegions (s.rd ++ s.wr) (s.gpr .r19 + BitVec.ofNat 64 o) (8 * (rs.length + 1)))
    (k : ∀ s', Only (.r0 :: rs) s s' →
      s'.lr = s.mem.readW (s.gpr .r19 + BitVec.ofNat 64 (o + 8 * rs.length)) 64 →
      (∀ i (h : i < rs.length),
        s'.gpr rs[i] = s.mem.readW (s.gpr .r19 + BitVec.ofNat 64 (o + 8 * i)) 64) → WP isa (.block is) s' Q) :
    WP isa (.block (restoreRegsAt o rs ++ is)) s Q := by
  simp only [restoreRegsAt, List.cons_append, List.nil_append, List.append_assoc]
  refine wp_ldL (a := s.gpr .r19 + BitVec.ofNat 64 (o + 8 * rs.length)) (by decide)
    ⟨by omega_using [ho], by omega_using [ho]⟩ rfl
    (by rw [← ofNat_add']; exact inRegions_off hin (by omega_using [])) fun s₀ u₀ _ => ?_
  refine WP.cons exec_mtlr ?_
  -- `s₁ = { s₀ with lr := s₀.gpr r0 }`
  have hl₁ : ({ s₀ with lr := s₀.gpr .r0 } : State).lr =
      s.mem.readW (s.gpr .r19 + BitVec.ofNat 64 (o + 8 * rs.length)) 64 := u₀.gpr
  have u₁ : Only [.r0] s { s₀ with lr := s₀.gpr .r0 } :=
    ⟨fun r hr => u₀.other r (by simpa using hr), u₀.mem, u₀.rd, u₀.wr, u₀.sp⟩
  generalize ({ s₀ with lr := s₀.gpr .r0 } : State) = s₁ at hl₁ u₁
  have hz : (rs.zipIdx.map (·.1)).Nodup := by rw [List.zipIdx_map_fst]; exact hnd
  have g₁ : s₁.gpr .r19 = s.gpr .r19 := u₁.get .r19 (by decide)
  have hmem : ∀ p ∈ rs.zipIdx, ∀ st : State, st.gpr .r19 = s.gpr .r19 → st.rd = s.rd → st.wr = s.wr →
      (o + 8 * p.2) % 4 = 0 ∧ o + 8 * p.2 < 2 ^ 15 ∧
        InRegions (st.rd ++ st.wr) (st.gpr .r19 + BitVec.ofNat 64 (o + 8 * p.2)) 8 := by
    intro p hp st g r w
    obtain ⟨-, h₂, -⟩ := List.mem_zipIdx (x := p.1) (i := p.2) hp
    refine ⟨by omega_using [ho], by omega_using [ho, h₂], ?_⟩
    rw [g, r, w, ← ofNat_add']; exact inRegions_off hin (by omega_using [h₂])
  refine loads_ok _ (fun p hp => by simpa using (List.mem_filter.mp hp).2) (nodup_fst hz _)
    (fun p hp => hmem p (List.mem_filter.mp hp).1 s₁ g₁ u₁.rd u₁.wr) fun s₂ o₂ l₂ v₂ => ?_
  have g₂ : s₂.gpr .r19 = s.gpr .r19 := by
    rw [o₂.gpr .r19 fun h => by
      obtain ⟨p, hp, e⟩ := List.mem_map.mp h
      have := (List.mem_filter.mp hp).2
      simp [e] at this, g₁]
  have hidx : ∀ i (h : i < rs.length), (rs[i], i) ∈ rs.zipIdx := fun i h => by
    have := List.getElem_mem (l := rs.zipIdx) (n := i) (by simpa using h)
    simpa [List.getElem_zipIdx] using this
  have hm₂ : s₂.mem = s.mem := by rw [o₂.mem, u₁.mem]
  have hnd2 := nodup_fst hz (fun p => p.1 == .r19)
  generalize hL : rs.zipIdx.filter (fun p => p.1 == .r19) = L₂ at hnd2
  have hL₂ : ∀ p ∈ L₂, p.1 = .r19 ∧ p ∈ rs.zipIdx := fun p hp => by
    rw [← hL] at hp; have := List.mem_filter.mp hp; exact ⟨by simpa using this.2, this.1⟩
  have fin : ∀ s₃ : State, Only (L₂.map (·.1)) s₂ s₃ → s₃.lr = s₂.lr →
      (∀ i (h : i < rs.length), rs[i] = .r19 → s₃.gpr .r19 = s.mem.readW (s.gpr .r19 + BitVec.ofNat 64 (o + 8 * i)) 64) →
      WP isa (.block is) s₃ Q := fun s₃ o₃ l₃ v₃ => k s₃ ((show Only (.r0 ::
        ((rs.zipIdx.filter (fun p => p.1 != .r19)).map (·.1) ++ L₂.map (·.1))) s s₃ from
        (u₁.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self).trans
          ((o₂.mono fun r hr => List.mem_cons_of_mem _ (List.mem_append_left _ hr)).trans
            (o₃.mono fun r hr => List.mem_cons_of_mem _ (List.mem_append_right _ hr)))) |>.mono fun r hr => by
        rcases List.mem_cons.mp hr with hr | hr
        · exact hr ▸ List.mem_cons_self
        rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
          rw [List.mem_filter] at hp
          have := (List.mem_zipIdx (x := p.1) (i := p.2) hp.1)
          rw [this.2.2]; exact List.mem_cons_of_mem _ (List.getElem_mem _)
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
          have := List.mem_zipIdx (x := p.1) (i := p.2) (hL₂ p hp).2
          rw [this.2.2]; exact List.mem_cons_of_mem _ (List.getElem_mem _)) (by rw [l₃, l₂, hl₁]) fun i h => by
        by_cases e : rs[i] = .r19
        · rw [e]; exact v₃ i h e
        · rw [o₃.get _ (fun hm => by
            obtain ⟨p, hp, ep⟩ := List.mem_map.mp hm
            exact e (ep ▸ (hL₂ p hp).1))]
          rw [v₂ (rs[i], i) (List.mem_filter.mpr ⟨hidx i h, by simpa using e⟩), u₁.mem, g₁]
  rcases L₂ with _ | ⟨p, _ | ⟨p', L⟩⟩
  · simp only [List.map_nil, List.nil_append]
    refine fin s₂ (Only.refl _ _) rfl fun i h e => absurd (hL ▸ List.mem_filter.mpr
      ⟨hidx i h, by simp [e]⟩ : (rs[i], i) ∈ ([] : List (Reg × Nat))) List.not_mem_nil
  · obtain ⟨hp1, hpz⟩ := hL₂ p List.mem_cons_self
    obtain ⟨-, hp2, hpr⟩ := List.mem_zipIdx (x := p.1) (i := p.2) hpz
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rw [hp1]
    refine wp_ldL (a := s₂.gpr .r19 + BitVec.ofNat 64 (o + 8 * p.2)) (by decide)
      ⟨by omega_using [ho, hp2], by omega_using [ho]⟩
      rfl (by rw [o₂.rd, o₂.wr, u₁.rd, u₁.wr, g₂, ← ofNat_add']; exact inRegions_off hin (by omega_using [hp2]))
      fun s₃ u₃ l₃ => fin s₃ (by rw [List.map_cons, List.map_nil, hp1]; exact Only.ofUpd u₃) l₃ fun i h e => ?_
    have hi : i = p.2 := by
      have hm : (rs[i], i) ∈ [p] := hL ▸ List.mem_filter.mpr ⟨hidx i h, by simp [e]⟩
      rw [← List.mem_singleton.mp hm]
    subst hi
    rw [u₃.gpr, hm₂, g₂]
  · obtain ⟨h₁, -⟩ := hL₂ p List.mem_cons_self
    obtain ⟨h₂, -⟩ := hL₂ p' (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, h₁, h₂, true_or, not_true_eq_false, false_and]
      at hnd2

end

end VG.Proof.SlhDsa.PPC64LE
