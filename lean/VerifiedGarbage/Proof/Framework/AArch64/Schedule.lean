module

public import VerifiedGarbage.Impl.AArch64Schedule
public import VerifiedGarbage.Proof.Framework.AArch64.Interleave
import VerifiedGarbage.Proof.Framework.Interleave
public import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# AArch64: a reordered block runs as the block does

`ok xb ks l` checks, on footprints (`Interleave.lean`), that each instruction
`schedule ks l` takes is independent of those it overtakes: of all that they
read and write together, two numbers (`packs`).
-/

@[expose] public section

namespace VG.AArch64.Schedule

open VG VG.AArch64.Interleave
open VG.Impl.AArch64Schedule (schedule)

/-- What an instruction reads or writes, as one number: whether it reads
memory at any address (or writes any), the flags, the registers, the vector
registers and the bytes at the base. -/
def pack (a c : Bool) (g v m : Nat) : Nat :=
  m <<< 66 ||| v <<< 34 ||| g <<< 2 ||| c.toNat <<< 1 ||| a.toNat

/-- What footprint `f` reads and what it writes, unless it writes the base
`xb` or is of bytes too far from it. -/
def packs (xb : Reg) (f : Fp) : Option (Nat × Nat) :=
  if !(f.gw.testBit xb.ctorIdx) && f.mr >>> 65536 == 0 && f.mw >>> 65536 == 0 then
    some (pack f.ma f.cr f.gr f.vr f.mr, pack (f.mw != 0) f.cw f.gw f.vw f.mw)
  else none

/-- `k n`, with `n` evaluated. -/
def force (n : Nat) (k : Nat → Bool) : Bool :=
  Nat.casesOn (motive := fun _ => Bool) (Nat.succ n) (k n) (fun m => k m)

theorem force_eq (n : Nat) (k : Nat → Bool) : force n k = k n := rfl

/-- An instruction that reads `r` and writes `w` is independent of those before
place `k`, and of others that read `R` and write `W` in all. -/
def free (r w : Nat) : Nat → List (Option (Nat × Nat)) → Nat → Nat → Bool
  | 0, _, R, W => Nat.beq (Nat.land W r) 0 && Nat.beq (Nat.land w R) 0 && Nat.ble (Nat.land W w) 1
  | _ + 1, [], _, _ => false
  | k + 1, some (r', w') :: gs, R, W =>
    force (Nat.lor R r') fun R => force (Nat.lor W w') fun W => free r w k gs R W
  | _ + 1, none :: _, _, _ => false

def okF : List Nat → List (Option (Nat × Nat)) → Bool
  | [], _ => true
  | k :: ks, gs =>
    match gs[k]? with
    | some (some (r, w)) => free r w k gs 0 0 && okF ks (gs.eraseIdx k)
    | some none => k == 0 && okF ks (gs.eraseIdx k)
    | none => true

def packed (xb : Reg) (i : Instr) : Option (Nat × Nat) := (fp xb i).bind (packs xb)

def ok (xb : Reg) (ks : List Nat) (l : List Instr) : Bool := okF ks (l.map (packed xb))

kernel_fn ok

/-- `R` and `W` have the bits of all that `F` reads and writes. -/
structure Covers (xb : Reg) (F : Fp) (R W : Nat) : Prop where
  gr : ∀ i, F.gr.testBit i = true → R.testBit (i + 2) = true
  gw : ∀ i, F.gw.testBit i = true → W.testBit (i + 2) = true
  vr : ∀ i, F.vr.testBit i = true → R.testBit (i + 34) = true
  vw : ∀ i, F.vw.testBit i = true → W.testBit (i + 34) = true
  cr : F.cr = true → R.testBit 1 = true
  cw : F.cw = true → W.testBit 1 = true
  mr : ∀ i, F.mr.testBit i = true → R.testBit (i + 66) = true
  mw : ∀ i, F.mw.testBit i = true → W.testBit (i + 66) = true
  ma : F.ma = true → R.testBit 0 = true
  aw : ∀ i, F.mw.testBit i = true → W.testBit 0 = true
  nb : F.gw.testBit xb.ctorIdx = false
  fmr : ∀ o, F.mr.testBit o = true → o < 2 ^ 64
  fmw : ∀ o, F.mw.testBit o = true → o < 2 ^ 64

theorem pack_g (a c : Bool) (g v m i : Nat) (h : g.testBit i = true) : (pack a c g v m).testBit (i + 2) = true := by
  simp [pack, Nat.testBit_shiftLeft, h]

theorem pack_v (a c : Bool) (g v m i : Nat) (h : v.testBit i = true) : (pack a c g v m).testBit (i + 34) = true := by
  simp [pack, Nat.testBit_shiftLeft, h]

theorem pack_m (a c : Bool) (g v m i : Nat) (h : m.testBit i = true) : (pack a c g v m).testBit (i + 66) = true := by
  simp [pack, Nat.testBit_shiftLeft, h]

theorem pack_c (a : Bool) {c : Bool} (g v m : Nat) (h : c = true) : (pack a c g v m).testBit 1 = true := by
  subst h
  simp [pack, Nat.testBit_shiftLeft, show Nat.testBit 2 1 = true from rfl]

theorem pack_a {a : Bool} (c : Bool) (g v m : Nat) (h : a = true) : (pack a c g v m).testBit 0 = true := by
  subst h
  simp [pack]

theorem Covers.of {xb : Reg} {F : Fp} {r w : Nat} (h : packs xb F = some (r, w)) : Covers xb F r w := by
  simp only [packs, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true,
    Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, rfl, rfl⟩ := h
  exact {
    gr := pack_g _ _ _ _ _, gw := pack_g _ _ _ _ _, vr := pack_v _ _ _ _ _, vw := pack_v _ _ _ _ _
    cr := pack_c _ _ _ _, cw := pack_c _ _ _ _, mr := pack_m _ _ _ _ _, mw := pack_m _ _ _ _ _
    ma := pack_a _ _ _ _
    aw := fun i hi => pack_a _ _ _ _ (bne_iff_ne.mpr fun e => by rw [e, Nat.zero_testBit] at hi; cases hi)
    nb := h1, fmr := fun _ => lt_pow h2, fmw := fun _ => lt_pow h3 }

theorem lor_bit {a b i : Nat} (h : a.testBit i = true ∨ b.testBit i = true) : (Nat.lor a b).testBit i = true := by
  show (a ||| b).testBit i = true
  rw [Nat.testBit_or, Bool.or_eq_true]; exact h

theorem Covers.mono {xb : Reg} {F : Fp} {r w R W : Nat} (h : Covers xb F r w)
    (hr : ∀ i, r.testBit i = true → R.testBit i = true) (hw : ∀ i, w.testBit i = true → W.testBit i = true) :
    Covers xb F R W :=
  ⟨fun i x => hr _ (h.gr i x), fun i x => hw _ (h.gw i x), fun i x => hr _ (h.vr i x), fun i x => hw _ (h.vw i x),
    fun x => hr _ (h.cr x), fun x => hw _ (h.cw x), fun i x => hr _ (h.mr i x), fun i x => hw _ (h.mw i x),
    fun x => hr _ (h.ma x), fun i x => hw _ (h.aw i x), h.nb, h.fmr, h.fmw⟩

theorem apart {a b i : Nat} (h : Nat.land a b = 0) (ha : a.testBit i = true) (hb : b.testBit i = true) : False := by
  have := congrArg (fun n => Nat.testBit n i) (show a &&& b = 0 from h)
  simp [Nat.testBit_and, ha, hb] at this

theorem apart1 {a b i : Nat} (h : Nat.land a b ≤ 1) (ha : a.testBit (i + 1) = true) (hb : b.testBit (i + 1) = true) :
    False := by
  have e : (a &&& b).testBit (i + 1) = true := by rw [Nat.testBit_and, ha, hb]; rfl
  have := Nat.ge_two_pow_of_testBit e
  have h2 : 2 ^ 1 ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  exact absurd (Nat.le_trans h2 (Nat.le_trans this h)) (by decide)

theorem Covers.indep {xb : Reg} {F G : Fp} {R W r w : Nat} (hF : Covers xb F R W) (hG : Covers xb G r w)
    (h1 : Nat.land W r = 0) (h2 : Nat.land w R = 0) (h3 : Nat.land W w ≤ 1) : Indep xb F G where
  gw_gr i h := Bool.eq_false_iff.mpr fun g => apart h1 (hF.gw i h) (hG.gr i g)
  gw_gw i h := Bool.eq_false_iff.mpr fun g => apart1 h3 (hF.gw i h) (hG.gw i g)
  gw_gr' i h := Bool.eq_false_iff.mpr fun g => apart h2 (hG.gw i h) (hF.gr i g)
  vw_vr i h := Bool.eq_false_iff.mpr fun g => apart h1 (hF.vw i h) (hG.vr i g)
  vw_vw i h := Bool.eq_false_iff.mpr fun g => apart1 h3 (hF.vw i h) (hG.vw i g)
  vw_vr' i h := Bool.eq_false_iff.mpr fun g => apart h2 (hG.vw i h) (hF.vr i g)
  cw h := ⟨Bool.eq_false_iff.mpr fun g => apart h1 (hF.cw h) (hG.cr g),
    Bool.eq_false_iff.mpr fun g => apart1 (i := 0) h3 (hF.cw h) (hG.cw g)⟩
  cw' h := Bool.eq_false_iff.mpr fun g => apart h2 (hG.cw h) (hF.cr g)
  mw_mr i h := Bool.eq_false_iff.mpr fun g => apart h1 (hF.mw i h) (hG.mr i g)
  mw_mw i h := Bool.eq_false_iff.mpr fun g => apart1 h3 (hF.mw i h) (hG.mw i g)
  mw_mr' i h := Bool.eq_false_iff.mpr fun g => apart h2 (hG.mw i h) (hF.mr i g)
  nb := hF.nb
  nb' := hG.nb
  fmr := hF.fmr
  fmw := hF.fmw
  gmr := hG.fmr
  gmw := hG.fmw
  ma_mw h i := Bool.eq_false_iff.mpr fun g => apart h2 (hG.aw i g) (hF.ma h)
  ma_mw' h i := Bool.eq_false_iff.mpr fun g => apart h1 (hF.aw i g) (hG.ma h)

theorem free_indep {xb : Reg} {f : Fp} {r w : Nat} (hf : Covers xb f r w) :
    ∀ {k : Nat} {l : List Instr} {R W : Nat}, free r w k (l.map (packed xb)) R W = true →
      (∀ F, Covers xb F R W → Indep xb F f) ∧ ∀ x ∈ l.take k, ∃ F, fp xb x = some F ∧ Indep xb F f
  | 0, _, _, _, h => by
    simp only [free, Bool.and_eq_true] at h
    exact ⟨fun F hF => hF.indep hf (Nat.eq_of_beq_eq_true h.1.1) (Nat.eq_of_beq_eq_true h.1.2) (Nat.le_of_ble_eq_true h.2),
      fun x hx => by simp at hx⟩
  | _ + 1, [], _, _, h => by simp [free] at h
  | k + 1, y :: l, R, W, h => by
    simp only [List.map_cons] at h
    rcases hy : packed xb y with _ | ⟨r', w'⟩
    · rw [hy] at h; simp [free] at h
    · rw [hy] at h
      simp only [free, force_eq] at h
      obtain ⟨g, hg, hp⟩ := Option.bind_eq_some_iff.mp hy
      obtain ⟨h1, h2⟩ := free_indep hf h
      refine ⟨fun F hF => h1 F (hF.mono (fun _ e => lor_bit (.inl e)) fun _ e => lor_bit (.inl e)), fun x hx => ?_⟩
      rw [List.take_succ_cons] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨g, hg, h1 g ((Covers.of hp).mono (fun _ e => lor_bit (.inr e)) fun _ e => lor_bit (.inr e))⟩
      · exact h2 x hx

theorem split_at {l : List Instr} {k : Nat} {i : Instr} (h : l[k]? = some i) :
    l = l.take k ++ i :: l.drop (k + 1) := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.getElem_cons_drop, List.take_append_drop]

theorem eraseIdx_eq (l : List Instr) (k : Nat) : l.eraseIdx k = l.take k ++ l.drop (k + 1) :=
  List.eraseIdx_eq_take_drop_succ l k

theorem map_erase {α β : Type} (f : α → β) : ∀ (l : List α) (k : Nat), (l.eraseIdx k).map f = (l.map f).eraseIdx k
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | x :: l, k + 1 => by simp only [List.eraseIdx_cons_succ, List.map_cons, map_erase f l k]

/-- Taking an independent instruction first. -/
theorem run_pull {xb : Reg} {a b : List Instr} {i : Instr} {f : Fp} (hf : fp xb i = some f)
    (ha : ∀ x ∈ a, ∃ F, fp xb x = some F ∧ Indep xb F f) (s : State) :
    runBlock isa (a ++ i :: b) s = runBlock isa (i :: (a ++ b)) s := by
  rw [runBlock_append]
  show _ = (exec i s).bind (runBlock isa (a ++ b))
  have e : runBlock isa (a ++ b) = fun u => (runBlock isa a u).bind (runBlock isa b) := funext (runBlock_append a b)
  rw [e, ← Option.bind_assoc, comm_block (y := i) (fun x hx => by
    obtain ⟨F, h1, h2⟩ := ha x hx; exact ⟨F, f, h1, hf, h2⟩) s, Option.bind_assoc]
  rfl

theorem run_eq {xb : Reg} : ∀ (ks : List Nat) {l : List Instr}, ok xb ks l = true → ∀ s,
    runBlock isa (schedule ks l) s = runBlock isa l s
  | [], _, _, _ => rfl
  | k :: ks, l, h, s => by
    unfold schedule
    rcases hi : l[k]? with _ | i
    · rfl
    simp only [ok, okF, List.getElem?_map, hi, Option.map_some] at h
    have tail : okF ks ((l.map (packed xb)).eraseIdx k) = true →
        ∀ u, runBlock isa (schedule ks (l.eraseIdx k)) u = runBlock isa (l.eraseIdx k) u := fun h u =>
      run_eq ks (by rw [ok, map_erase]; exact h) u
    rcases hf : packed xb i with _ | ⟨r, w⟩
    · simp only [hf, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      show (exec i s).bind _ = _
      rw [funext (tail h)]
      cases l with
      | nil => cases hi
      | cons y l => cases hi; rfl
    · simp only [hf, Bool.and_eq_true] at h
      obtain ⟨f, hf, hp⟩ := Option.bind_eq_some_iff.mp hf
      show (exec i s).bind _ = _
      rw [funext (tail h.2), eraseIdx_eq]
      conv => rhs; rw [split_at hi]
      exact (run_pull hf (free_indep (Covers.of hp) h.1).2 s).symm

/-- The reordered block, and code after it. -/
theorem WP.schedule {xb : Reg} {ks : List Nat} {l rest : List Instr} (h : ok xb ks l = true) {s : State}
    {Q : State → Prop} (w : WP isa (.block (l ++ rest)) s Q) : WP isa (.block (schedule ks l ++ rest)) s Q := by
  obtain ⟨t, x, hq⟩ := VG.Interleave.runBlock_of_WP w
  rw [runBlock_append] at x
  exact WP.of_runBlock ⟨t, by rw [runBlock_append, funext (run_eq ks h)]; exact x, hq⟩

end VG.AArch64.Schedule
