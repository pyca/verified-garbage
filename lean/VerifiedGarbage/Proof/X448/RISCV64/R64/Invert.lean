module

public import VerifiedGarbage.Proof.X448.RISCV64.R64.Ladder
public import VerifiedGarbage.Proof.X448.Invert
public import VerifiedGarbage.Proof.X448.RISCV64.Invert
import VerifiedGarbage.Proof.X25519.RISCV64.Instr
import VerifiedGarbage.Proof.Framework.RISCV64.Call
import VerifiedGarbage.Proof.Framework.Offset

/-!
# X448 on RISC-V, 64-bit limbs: the inversion

`invert` of `Impl/X448/RISCV64/R64.lean` computes `z^(p-2)` into `R` for the
element `z` at `Z2` by the addition chain of `Proof/X448/Invert.lean`
(`invertQ_ok`): runs of squarings (`sqn_ok`, with in-place runs sharing one loop body),
the chain as far as `z^(2²²³ - 1)` in `R` and `z^(2²²² - 1)` in `T6`
(`chain223_ok`, which Ed448's square root shares), then its two final
factors. The chain's slots `T0`–`T6` are separate from the slots `qs` the
caller keeps (`TempsOk`), whose elements it keeps.
-/

@[expose] public section

namespace VG.Proof.X448.RISCV64.R64
section

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.X448.RISCV64.R64 VG.Proof.X25519 VG.Proof.X25519.RISCV64
open VG.Impl.X448.RISCV64 (X2 Z2 R ACC)
open VG.Proof.X448.RISCV64 (FS SlotsOk SlotsOk.mono SlotsOk.congr upd upd_self upd_of_ne IQ Sep1 sep1_get)
open VG.Spec.X448 (P Fe)

/-! ## Separate slots -/

/-- The chain's temporaries. -/
abbrev TQ : List Nat := [T0, T1, T2, T3, T4, T5, T6]

/-- The temporaries are separate from the slots `qs`, and not among them. -/
def TempsOk (qs : List Nat) : Bool := TQ.all fun t => Sep8 t qs && !qs.contains t

theorem temps_get {qs : List Nat} (h : TempsOk qs = true) {t : Nat} (ht : t ∈ TQ) :
    Sep8 t qs = true ∧ t ∉ qs := by
  have := List.all_eq_true.mp h t ht
  simp only [Bool.and_eq_true] at this
  refine ⟨this.1, fun hm => ?_⟩
  have h2 := this.2
  rw [List.contains_iff_mem.mpr hm] at h2
  contradiction

theorem sep8_cons {o x : Nat} {l : List Nat} (h1 : Sep8 o [x] = true) (h2 : Sep8 o l = true) :
    Sep8 o (x :: l) = true := by
  simp only [Sep8, Sep1, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨⟨⟨h1.1.1.1, h1.1.1.2, h2.1.1.2⟩, h2.1.2⟩, h1.2, h2.2⟩

/-- `Sep8 o` of a list of literal slots in front of `qs`, from `Sep8 o qs`. -/
macro "sep8" : tactic =>
  `(tactic| repeat (first | with_reducible assumption | refine sep8_cons (by decide) ?_))

theorem upd_upd (v : Nat → Fe) (o : Nat) (x y : Fe) : upd (upd v o x) o y = upd v o y := by
  funext q; by_cases h : q = o
  · subst h; rw [upd_self, upd_self]
  · rw [upd_of_ne _ _ h, upd_of_ne _ _ h, upd_of_ne _ _ h]

section
variable {b : Addr} {s0 : State} {a : BitVec 64}

theorem Cur.congr {s : State} {c : BitVec 64} {qs qs' : List Nat} {v w : Nat → Fe}
    (h : Cur b s0 a c qs v s) (hq : ∀ q ∈ qs', q ∈ qs) (hv : ∀ q ∈ qs', v q = w q) :
    Cur b s0 a c qs' w s :=
  ⟨h.ctx, h.stp, h.t2, h.t1, (h.slots.mono hq).congr hv⟩

/-- `Cur` with any counter in `t1`. -/
abbrev CurE (b : Addr) (s0 : State) (a : BitVec 64) (qs : List Nat) (v : Nat → Fe) (s : State) : Prop :=
  ∃ c, Cur b s0 a c qs v s

theorem opMulE {o x y : Nat} {qs : List Nat} {v : Nat → Fe} (hq : Sep8 o qs = true)
    (ho : o + 56 ≤ ACC) (hx : x ∈ qs) (hy : y ∈ qs) {s : State} (h : CurE b s0 a qs v s) :
    WP isa (mul o x y) s (CurE b s0 a (o :: qs) (upd v o (v x * v y))) :=
  let ⟨c, h⟩ := h
  WP.mono (opMul hq ho hx hy h) fun _ h' => ⟨c, h'⟩

/-! ## Runs of squarings -/

/-- The loop of `sqn o x n` from `sL`, before the iteration that leaves `m - 1`
squarings to do. -/
abbrev SqInv (b : Addr) (s0 : State) (a : BitVec 64) (o n : Nat) (qs : List Nat) (v : Nat → Fe) (y : Fe)
    (m : Nat) (s : State) : Prop :=
  Cur b s0 a (BitVec.ofNat 64 m) (o :: qs) (upd v o (VG.Proof.X448.sqn y (n - m))) s

theorem sep8_self {o : Nat} {qs : List Nat} (hq : Sep8 o qs = true) (ho : o + 56 ≤ ACC) :
    Sep8 o (o :: qs) = true := by
  refine sep8_cons ?_ hq
  obtain h8 := sep8_o hq
  have hA : ACC = 952 := rfl
  simp only [Sep8, Sep1, List.all_cons, List.all_nil, Bool.and_true, beq_self_eq_true,
    Bool.true_or, Bool.true_and, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega_using [ho, h8]

theorem sqStep_ok {o n : Nat} {qs : List Nat} {v : Nat → Fe} {y : Fe} (hq : Sep8 o qs = true)
    (ho : o + 56 ≤ ACC) {m : Nat} (hm : 1 ≤ m) (hmn : m ≤ n) (hn : n ≤ 2048) {s : State}
    (h : SqInv b s0 a o n qs v y m s) :
    WP isa (sqStep o) s fun s' => SqInv b s0 a o n qs v y (m - 1) s' ∧
      (s'.gpr .t1 != 0) = decide (m - 1 ≠ 0) := by
  unfold sqStep
  refine WP.seq (wp_subi (by decide) fun s1 u1 => WP.block_nil ?_)
  obtain h1 : Cur b s0 a (BitVec.ofNat 64 (m - 1)) (o :: qs) (upd v o (VG.Proof.X448.sqn y (n - m))) s1 :=
    ⟨h.ctx.of_rest (u1.rest (ws := [.t1]) (by decide)) (by decide),
      h.stp.trans (Stp.of_rest (u1.rest (ws := [.t1]) (by decide)) (by decide) u1.mem),
      by rw [u1.other _ (by decide), h.t2],
      by rw [u1.gpr, h.t1, ofNat_sub_one hm (by omega_using [hmn, hn])],
      by rw [u1.mem]; exact h.slots⟩
  refine WP.mono (opMul (o := o) (x := o) (y := o) (sep8_self hq ho) ho List.mem_cons_self
    List.mem_cons_self h1) fun s2 h2 => ⟨h2.congr (fun q hq => List.mem_cons_of_mem _ hq) fun q _ => ?_, ?_⟩
  · rw [upd_upd, upd_self, show n - (m - 1) = n - m + 1 by omega_using [hm, hmn]]; rfl
  · rw [h2.t1, ofNat_ne_zero (by omega_using [hmn, hn])]

/-- `[o] = [x]^(2^n)`. -/
theorem sqn_ok {o x n : Nat} {qs : List Nat} {v : Nat → Fe} (hn1 : 1 ≤ n) (hn : n ≤ 2048)
    (hq : Sep8 o qs = true) (ho : o + 56 ≤ ACC) (hx : x ∈ qs) {s : State} (h : CurE b s0 a qs v s) :
    WP isa (Impl.X448.RISCV64.R64.sqn o x n) s (CurE b s0 a (o :: qs) (upd v o (VG.Proof.X448.sqn (v x) n))) := by
  unfold Impl.X448.RISCV64.R64.sqn
  by_cases h1 : n = 1
  · subst h1
    exact opMulE hq ho hx hx h
  · simp only [h1, ↓reduceIte]
    by_cases hox : o = x ∧ n < 2048
    · have hxx := hox.1
      subst x
      rw [ite_eq_left hox]
      obtain ⟨c, h⟩ := h
      refine WP.seq (wp_li hox.2 fun s1 u1 => WP.block_nil ?_)
      have hi : SqInv b s0 a o n qs v (v o) n s1 := by
        refine ⟨h.ctx.of_rest (u1.rest (ws := [.t1]) (by decide)) (by decide),
          h.stp.trans (Stp.of_rest (u1.rest (ws := [.t1]) (by decide)) (by decide) u1.mem),
          by rw [u1.other _ (by decide), h.t2], by rw [u1.gpr], ?_⟩
        rw [u1.mem, Nat.sub_self]
        refine (h.slots.mono (fun q hq => ?_)).congr (fun q _ => ?_)
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact hx
          · exact hq
        · by_cases he : q = o
          · subst q; rw [upd_self]; rfl
          · rw [upd_of_ne _ _ he]
      refine WP.mono (Q := SqInv b s0 a o n qs v (v o) 0) (WP.loop (M := isa)
        (fun m s' => 1 ≤ m ∧ m ≤ n ∧ SqInv b s0 a o n qs v (v o) m s') ?_ n s1
          ⟨hn1, Nat.le_refl _, hi⟩) fun s' h' => ⟨_, by
            have := h'.slots; rw [Nat.sub_zero] at this; exact ⟨h'.ctx, h'.stp, h'.t2, h'.t1, this⟩⟩
      rintro m s' ⟨hm1, hm2, hl⟩
      refine WP.mono (sqStep_ok hq ho hm1 hm2 hn hl) fun s'' ⟨hl', hz⟩ => ?_
      by_cases hm : m - 1 = 0
      · exact .inl ⟨by rw [eval_nonzero, hz]; simp [hm], by rw [hm] at hl'; exact hl'⟩
      · exact .inr ⟨by rw [eval_nonzero, hz]; simp [hm], m - 1, by omega_using [hm1],
          by omega_using [hm], by omega_using [hm2], hl'⟩
    · rw [ite_eq_right hox]
      refine WP.seq (WP.mono (opMulE hq ho hx hx h) fun s1 ⟨c1, h1'⟩ => ?_)
      refine WP.seq (wp_li (by omega_using [hn]) fun s2 u2 => WP.block_nil ?_)
      obtain h2 : SqInv b s0 a o n qs v (v x) (n - 1) s2 :=
        ⟨h1'.ctx.of_rest (u2.rest (ws := [.t1]) (by decide)) (by decide),
          h1'.stp.trans (Stp.of_rest (u2.rest (ws := [.t1]) (by decide)) (by decide) u2.mem),
          by rw [u2.other _ (by decide), h1'.t2], by rw [u2.gpr],
          by rw [u2.mem, show n - (n - 1) = 1 by omega_using [hn1]]; exact h1'.slots⟩
      refine WP.mono (Q := SqInv b s0 a o n qs v (v x) 0) (WP.loop (M := isa)
        (fun m s' => 1 ≤ m ∧ m < n ∧ SqInv b s0 a o n qs v (v x) m s') ?_ (n - 1) s2
          ⟨by omega_using [hn1, h1], by omega_using [hn1], h2⟩) fun s' h' => ⟨_, by
            have := h'.slots; rw [Nat.sub_zero] at this; exact ⟨h'.ctx, h'.stp, h'.t2, h'.t1, this⟩⟩
      rintro m s' ⟨hm1, hm2, hl⟩
      refine WP.mono (sqStep_ok hq ho hm1 (Nat.le_of_lt hm2) hn hl) fun s'' ⟨hl', hz⟩ => ?_
      by_cases hm : m - 1 = 0
      · exact .inl ⟨by rw [eval_nonzero, hz]; simp [hm], by rw [hm] at hl'; exact hl'⟩
      · exact .inr ⟨by rw [eval_nonzero, hz]; simp [hm], m - 1, by omega_using [hm1], by omega_using [hm], by omega_using [hm2], hl'⟩

/-- Instantiate the offsets of the pointer-relative square at a fixed slot. -/
private def placeSquare (o : Nat) : Instr → Instr
  | .load width rd .a3 off => .load width rd .a3 (if off < 56 then o + off else off)
  | .store width rs .a3 off => .store width rs .a3 (if off < 56 then o + off else off)
  | instr => instr

private theorem squareAddr {o off : Nat} (ho : o + 56 ≤ 2048) (hd : off < 56)
    {s : State} (h : s.gpr .t2 = s.gpr .a3 + BitVec.ofNat 64 o) (bytes : Nat) :
    addr s bytes .t2 off = addr s bytes .a3 (o + off) := by
  have e : s.gpr .t2 + BitVec.ofNat 64 off = s.gpr .a3 + BitVec.ofNat 64 (o + off) := by
    rw [h, BitVec.ofNat_add, BitVec.add_assoc]
  simp [addr, show off < 2048 by omega, show o + off < 2048 by omega, e]

private theorem exec_pointSquare {o : Nat} (ho : o + 56 ≤ 2048) {s : State}
    (h : s.gpr .t2 = s.gpr .a3 + BitVec.ofNat 64 o) (i : Instr) :
    exec (pointSquare i) s = exec (placeSquare o i) s := by
  cases i with
  | load width rd base off =>
    cases base <;> simp only [pointSquare, placeSquare]
    by_cases hd : off < 56
    · simp [hd, exec, squareAddr ho hd h]
    · simp [hd]
  | store width rs base off =>
    cases base <;> simp only [pointSquare, placeSquare]
    by_cases hd : off < 56
    · simp [hd, exec, squareAddr ho hd h]
    · simp [hd]
  | _ => rfl

private theorem wp_pointSquare {o : Nat} (ho : o + 56 ≤ 2048) (is : List Instr)
    (keep : ∀ i ∈ is, dstOf (placeSquare o i) ≠ some .t2 ∧ dstOf (placeSquare o i) ≠ some .a3)
    {s : State} {Q : State → Prop} (h : s.gpr .t2 = s.gpr .a3 + BitVec.ofNat 64 o)
    (wp : WP isa (.block (is.map (placeSquare o))) s Q) :
    WP isa (.block (is.map pointSquare)) s Q := by
  induction is generalizing s with
  | nil => exact wp
  | cons i is ih =>
    obtain ⟨t, step, rest⟩ := WP.block_cons_iff.mp wp
    have k := keep i List.mem_cons_self
    refine WP.block_cons_iff.mpr ⟨t, (exec_pointSquare ho h i).trans step, ?_⟩
    exact ih (fun j hj => keep j (List.mem_cons_of_mem _ hj))
      (by rw [exec_gpr k.1 step, exec_gpr k.2 step, h]) rest

/-- The repeated squares in the common addition chain and the inversion's tail
write these slots. -/
abbrev runSlots : List Nat := [T1, T2, T3, T4, T5, T6, R]

private theorem squareAt (o : Nat) (ho : o ∈ runSlots) :
    (square 0 ++ reduce 0).map (placeSquare o) = square o ++ reduce o ∧
    ((square o ++ reduce o).all fun i => dstOf i != some .t2 && dstOf i != some .a3) = true := by
  simp only [runSlots, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem wp_squareAt {o : Nat} (ho : o ∈ runSlots) (ob : o + 56 ≤ ACC)
    {s : State} {Q : State → Prop} (hp : s.gpr .t2 = s.gpr .a3 + BitVec.ofNat 64 o)
    (wp : WP isa (mul o o o) s Q) :
    WP isa (.block ((square 0 ++ reduce 0).map pointSquare)) s Q := by
  obtain ⟨eq, keep⟩ := squareAt o ho
  apply wp_pointSquare (o := o) (by omega_using [ob, show ACC = 952 by rfl])
  · intro i hi
    have hi' : placeSquare o i ∈ square o ++ reduce o := eq ▸ List.mem_map.mpr ⟨i, hi, rfl⟩
    simpa using List.all_eq_true.mp keep _ hi'
  · exact hp
  · rw [eq]
    simpa only [mul, ↓reduceIte] using wp

private abbrev squareFrame (b : Addr) (o : Nat) : List Region :=
  [⟨b + BitVec.ofNat 64 o, 56⟩, ⟨b + BitVec.ofNat 64 ACC, 112⟩]

private theorem sharedStep_ok {o n : Nat} {qs : List Nat} {v : Nat → Fe} {y : Fe}
    (slot : o ∈ runSlots) (hq : Sep8 o qs = true) (ho : o + 56 ≤ ACC)
    {m : Nat} (hm : 1 ≤ m) (hmn : m ≤ n) (hn : n < 2048) {s : State}
    (h : SqInv b s0 a o n qs v y m s) (hp : s.gpr .t2 = b + BitVec.ofNat 64 o) :
    WP isa (.block (.addi .t1 .t1 (-1) :: ((square 0 ++ reduce 0).map pointSquare))) s fun t =>
      SqInv b s0 a o n qs v y (m - 1) t ∧ Frame (squareFrame b o) s.mem t.mem := by
  refine wp_subi (by decide) fun s1 u1 => ?_
  have h1 : Cur b s0 a (BitVec.ofNat 64 (m - 1)) (o :: qs) (upd v o (VG.Proof.X448.sqn y (n - m))) s1 := by
    have rest := u1.rest (ws := [.t1]) (by decide)
    have count : s1.gpr .t1 = BitVec.ofNat 64 (m - 1) := by
      rw [u1.gpr, h.t1, ofNat_sub_one hm (by omega_using [hmn, hn])]
    exact ⟨h.ctx.of_rest rest (by decide), h.stp.trans (Stp.of_rest rest (by decide) u1.mem),
      (u1.other _ (by decide)).trans h.t2, count, u1.mem ▸ h.slots⟩
  refine wp_squareAt slot ho (by rw [u1.other _ (by decide), hp, h1.ctx.a3]) ?_
  refine WP.mono (mulSF (sep8_self hq ho) ho List.mem_cons_self List.mem_cons_self h1.ctx h1.slots)
    fun t ⟨keep, frame, slots⟩ => ⟨?_, u1.mem ▸ frame⟩
  refine (h1.next keep (frame_FA ho frame) slots).congr (fun _ hq => List.mem_cons_of_mem _ hq) fun _ _ => ?_
  rw [upd_upd, upd_self, show n - (m - 1) = n - m + 1 by omega_using [hm, hmn]]
  rfl

private theorem sharedSquareRun_ok {o n : Nat} {qs : List Nat} {v : Nat → Fe}
    (slot : o ∈ runSlots) (hq : Sep8 o qs = true) (ho : o + 56 ≤ ACC) (hx : o ∈ qs)
    (n1 : 1 ≤ n) (nmax : n < 2048) {s : State} (h : CurE b s0 a qs v s)
    (hp : s.gpr .a4 = b + BitVec.ofNat 64 o) (count : s.gpr .a5 = BitVec.ofNat 64 n) :
    WP isa sharedSquareRun s fun t => Frame (squareFrame b o) s.mem t.mem ∧
      CurE b s0 (b + BitVec.ofNat 64 o) (o :: qs) (upd v o (VG.Proof.X448.sqn (v o) n)) t := by
  obtain ⟨c, h⟩ := h
  unfold sharedSquareRun
  refine WP.seq (wp_mv fun sT uT => wp_mv fun s1 u1 => WP.block_nil ?_)
  have first := uT.rest (ws := [.t2]) (by decide)
  have keep := u1.rest (ws := [.t1]) (by decide)
  have hi : SqInv b s0 (b + BitVec.ofNat 64 o) o n qs v (v o) n s1 := by
    refine ⟨(h.ctx.of_rest first (by decide)).of_rest keep (by decide),
      h.stp.trans ((Stp.of_rest first (by decide) uT.mem).trans (Stp.of_rest keep (by decide) u1.mem)),
      by rw [u1.other _ (by decide), uT.gpr, hp],
      by rw [u1.gpr, uT.other _ (by decide), count], ?_⟩
    rw [u1.mem, uT.mem, Nat.sub_self]
    refine (h.slots.mono (fun q hq => (List.mem_cons.mp hq).elim (· ▸ hx) id)).congr fun q _ => ?_
    by_cases he : q = o
    · subst q; rw [upd_self]; rfl
    · rw [upd_of_ne _ _ he]
  let Inv := fun m t => SqInv b s0 (b + BitVec.ofNat 64 o) o n qs v (v o) m t ∧ Frame (squareFrame b o) s.mem t.mem
  have fi : Frame (squareFrame b o) s.mem s1.mem := by rw [u1.mem, uT.mem]; exact Frame.refl _ _
  refine WP.mono (Q := Inv 0) (WP.loop (M := isa)
    (fun m t => 1 ≤ m ∧ m ≤ n ∧ Inv m t) ?_ n s1 ⟨n1, Nat.le_refl n, hi, fi⟩) fun t ⟨cur, fr⟩ =>
      ⟨fr, _, by simpa only [SqInv, Nat.sub_zero] using cur⟩
  rintro m t ⟨hm, hmn, cur, fr⟩
  refine WP.mono (sharedStep_ok slot hq ho hm hmn nmax cur
    cur.t2) fun u ⟨next, step⟩ => ?_
  have eval := VG.RISCV64.Steps.eval_nonzero_ofNat u .t1 (by omega_using [hmn, nmax]) next.t1
  by_cases done : m - 1 = 0
  · exact .inl ⟨by rw [eval, done]; rfl, done ▸ next, fr.trans step⟩
  · exact .inr ⟨by rw [eval, decide_eq_true done], m - 1, by omega_using [hm], by omega_using [done],
      by omega_using [hmn], next, fr.trans step⟩

private theorem spillFrame {b : Addr} {s : State} {sv d : Nat} (svb : sv + 56 ≤ ACC)
    (lo : sv ≤ d) (hi : d + 8 ≤ sv + 56) (v : BitVec 64) :
    Frame (squareFrame b sv) s.mem (s.mem.writeW (b + BitVec.ofNat 64 d) v) :=
  (Frame.refl _ _).writeW (by simp [squareFrame]) _
    (Offset.contains b lo hi (by omega_using [svb, show ACC = 952 by rfl]))

private theorem read_spill {b : Addr} {sv o d : Nat} {m m' : Mem} (svb : sv + 56 ≤ ACC)
    (sep : o + 56 ≤ sv ∨ sv + 56 ≤ o) (ob : o + 56 ≤ ACC)
    (lo : sv ≤ d) (hi : d + 8 ≤ sv + 56) (fr : Frame (squareFrame b o) m m') :
    m'.readW (b + BitVec.ofNat 64 d) 64 = m.readW (b + BitVec.ofNat 64 d) 64 := by
  have hA : ACC = 952 := rfl
  refine fr.readW (r := ⟨b + BitVec.ofNat 64 sv, 56⟩)
    (Offset.contains b lo hi (by omega_using [svb, hA])) ?_ (by decide)
  intro r hr
  simp only [squareFrame, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Offset.disjoint b (sep.elim Or.inr Or.inl) (by omega_using [svb, hA])
      (by omega_using [ob, hA])
  · exact Offset.disjoint b (.inl svb) (by omega_using [svb, hA]) (by omega_using [hA])

private theorem squareLoopAt_ok {sv o n : Nat} {qs : List Nat} {v : Nat → Fe}
    (svb : sv + 56 ≤ ACC) (sva : sv % 8 = 0)
    (slot : o ∈ runSlots) (hq : Sep8 o qs = true) (ob : o + 56 ≤ ACC) (hx : o ∈ qs)
    (hR : Sep8 sv qs = true) (noR : sv ∉ qs) (n1 : 1 ≤ n) (nmax : n < 2048)
    {s : State} (h : CurE b s0 a qs v s) :
    WP isa (squareLoopAt sv o n) s (CurE b s0 a (o :: qs) (upd v o (VG.Proof.X448.sqn (v o) n))) := by
  obtain ⟨c, h⟩ := h
  have hA : ACC = 952 := rfl
  have sep : o + 56 ≤ sv ∨ sv + 56 ≤ o := by
    rcases (sep1_get (sep8_sep1 hR) hx).1 with e | e | e
    · exact (noR (e ▸ hx)).elim
    · exact .inl e
    · exact .inr e
  unfold squareLoopAt
  refine WP.seq (sd_ok h.ctx (by omega_using [svb, sva, hA]) (by omega_using [svb, sva, hA]) fun s2 u2 => ?_)
  have c2 := h.ctx.of_rest (u2.rest []) (by decide)
  refine sd_ok c2 (by omega_using [svb, sva, hA]) (by omega_using [svb, sva, hA]) fun s3 u3 => ?_
  have c3 := c2.of_rest (u3.rest []) (by decide)
  refine wp_addi (by omega_using [ob, show ACC = 952 by rfl]) fun s4 u4 => ?_
  refine wp_li nmax fun s5 u5 => WP.block_nil ?_
  have c5 := (c3.of_rest (u4.rest (ws := [.a4]) (by decide)) (by decide)).of_rest
    (u5.rest (ws := [.a5]) (by decide)) (by decide)
  have fr2 : Frame (squareFrame b sv) s.mem s2.mem := u2.mem ▸ spillFrame svb (by omega_using [svb, sva, hA]) (by omega_using [svb, sva, hA]) _
  have fr3 : Frame (squareFrame b sv) s2.mem s3.mem := u3.mem ▸ spillFrame svb (by omega_using [svb, sva, hA]) (by omega_using [svb, sva, hA]) _
  have fs := fr2.trans fr3
  have h5 : Frame (squareFrame b sv) s.mem s5.mem := by rw [u5.mem, u4.mem]; exact fs
  have f5 : Frame [VG.Proof.X448.RISCV64.FA b] s.mem s5.mem := frame_FA (o := sv) svb h5
  have slots : SlotsOk s5.callEntry.mem b qs v := fun q hq =>
    slots_after (sep8_sep1 hR) svb h5 h.slots hq (fun e => noR (e ▸ hq))
  have cE : Ctx b s5.callEntry := ⟨c5.a3, c5.al, c5.wr⟩
  have ptr : s5.callEntry.gpr .a4 = b + BitVec.ofNat 64 o := by
    rw [State.callEntry_gpr _ (by decide), u5.other _ (by decide), u4.gpr, c3.a3]
  have count : s5.callEntry.gpr .a5 = BitVec.ofNat 64 n := by
    rw [State.callEntry_gpr _ (by decide), u5.gpr]
  obtain ⟨trace, t, run, fr, tCount, cur⟩ := sharedSquareRun_ok slot hq ob hx n1 nmax
    ⟨_, cE, Stp.refl _ _, rfl, rfl, slots⟩ ptr count
  have ra := cur.stp.rest.gpr .ra (by decide)
  have ret : isa.ret s5.callEntry t = some t := by simp only [isa, VG.RISCV64.ret, ra, ↓reduceIte]
  refine WP.seq ⟨_, t, Exec.call (call_callEntry s5) run ret, ?_⟩
  have loadRA : t.mem.readW (b + BitVec.ofNat 64 (sv + 16)) 64 = s.gpr .ra := by
    rw [read_spill svb sep ob (by omega_using [svb, sva, hA]) (by omega_using [svb, sva, hA]) fr, State.callEntry_mem, u5.mem, u4.mem,
      u3.mem, Mem.readW_writeW_self64, u2.gpr]
  have loadT2 : t.mem.readW (b + BitVec.ofNat 64 (sv + 8)) 64 = a := by
    rw [read_spill svb sep ob (by omega_using [svb, sva, hA]) (by omega_using [svb, sva, hA]) fr, State.callEntry_mem, u5.mem, u4.mem, u3.mem,
      Mem.readW_writeW_sep (Offset.sep b (.inl (by omega_using [svb, sva, hA])) (by omega_using [svb, sva, hA]) (by omega_using [svb, sva, hA])) (by decide),
      u2.mem, Mem.readW_writeW_self64, h.t2]
  refine ld_ok cur.ctx (by omega_using [svb, sva, hA]) (by omega_using [svb, sva, hA]) fun t1 l1 => ?_
  have ct1 := cur.ctx.of_rest (l1.rest (ws := [.ra]) (by decide)) (by decide)
  refine ld_ok ct1 (by omega_using [svb, sva, hA]) (by omega_using [svb, sva, hA]) fun t2 l2 => WP.block_nil ?_
  refine ⟨tCount, ct1.of_rest (l2.rest (ws := [.t2]) (by decide)) (by decide), h.stp.trans ⟨?_, ?_⟩,
    ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro r hr
      by_cases er : r = .ra
      · subst r; rw [l2.other _ (by decide), l1.gpr, loadRA]
      have hlink : r ∉ linkRegs := by cases r <;> simp_all [linkRegs, work]
      have ht2 : r ≠ .t2 := fun e => hr (e ▸ by decide)
      have ha4 : r ≠ .a4 := fun e => hr (e ▸ by decide)
      have ha5 : r ≠ .a5 := fun e => hr (e ▸ by decide)
      rw [l2.other _ ht2, l1.other _ er, cur.stp.rest.gpr _ hr,
        State.callEntry_gpr _ hlink, u5.other _ ha5, u4.other _ ha4, u3.gpr, u2.gpr]
    · rw [l2.rd, l1.rd, cur.stp.rest.rd, State.callEntry_rd, u5.rd, u4.rd, u3.rd, u2.rd]
    · rw [l2.wr, l1.wr, cur.stp.rest.wr, State.callEntry_wr, u5.wr, u4.wr, u3.wr, u2.wr]
    · rw [l2.sp, l1.sp, cur.stp.rest.sp, State.callEntry_sp, u5.sp, u4.sp, u3.sp, u2.sp]
  · rw [l2.mem, l1.mem]; exact f5.trans cur.stp.frame
  · rw [l2.gpr, l1.mem, loadT2]
  · rw [l2.other _ (by decide), l1.other _ (by decide), cur.t1]
  · rw [l2.mem, l1.mem]; exact cur.slots


/-- `squareLoopAt_ok`, saving in the dead result slot `R`. -/
private theorem squareLoop_ok {o n : Nat} {qs : List Nat} {v : Nat → Fe}
    (slot : o ∈ runSlots) (hq : Sep8 o qs = true) (ob : o + 56 ≤ ACC) (hx : o ∈ qs)
    (hR : Sep8 R qs = true) (noR : R ∉ qs) (n1 : 1 ≤ n) (nmax : n < 2048)
    {s : State} (h : CurE b s0 a qs v s) :
    WP isa (squareLoop o n) s (CurE b s0 a (o :: qs) (upd v o (VG.Proof.X448.sqn (v o) n))) :=
  squareLoopAt_ok (by decide) (by decide) slot hq ob hx hR noR n1 nmax h

/-! ## The shared product -/

/-- The products of the chain and of the inversion's tail: `[o] = [o] · [y]`. -/
abbrev mulPairs : List (Nat × Nat) :=
  [(T0, Z2), (T1, T0), (T2, T1), (T3, T2), (T4, T3), (T5, T4), (T6, T5), (T6, T3), (T6, T2),
    (T6, T1), (T6, T0), (T6, Z2), (R, T6)]

/-- Instantiate the offsets of the pointer-relative product at fixed slots. -/
private def placeMul (o y : Nat) : Instr → Instr
  | .load width rd .a3 off =>
    .load width rd .a3 (if off < 56 then o + off else if off < 112 then y + (off - 56) else off)
  | .store width rs .a3 off =>
    .store width rs .a3 (if off < 56 then o + off else if off < 112 then y + (off - 56) else off)
  | instr => instr

private theorem mulAddr {p off : Nat} (hp : p + 56 ≤ 2048) (hd : off < 56) {r : Reg}
    {s : State} (h : s.gpr r = s.gpr .a3 + BitVec.ofNat 64 p) (bytes : Nat) :
    addr s bytes r off = addr s bytes .a3 (p + off) := by
  have e : s.gpr r + BitVec.ofNat 64 off = s.gpr .a3 + BitVec.ofNat 64 (p + off) := by
    rw [h, BitVec.ofNat_add, BitVec.add_assoc]
  simp [addr, show off < 2048 by omega, show p + off < 2048 by omega, e]

private theorem exec_pointMul {o y : Nat} (ho : o + 56 ≤ 2048) (hy : y + 56 ≤ 2048) {s : State}
    (h2 : s.gpr .t2 = s.gpr .a3 + BitVec.ofNat 64 o) (h1 : s.gpr .t1 = s.gpr .a3 + BitVec.ofNat 64 y)
    (i : Instr) : exec (pointMul i) s = exec (placeMul o y i) s := by
  cases i with
  | load width rd base off =>
    cases base <;> simp only [pointMul, placeMul]
    by_cases hd : off < 56
    · simp [hd, exec, mulAddr ho hd h2]
    · by_cases hd' : off < 112
      · simp [hd, hd', exec, mulAddr hy (show off - 56 < 56 by omega) h1]
      · simp [hd, hd']
  | store width rs base off =>
    cases base <;> simp only [pointMul, placeMul]
    by_cases hd : off < 56
    · simp [hd, exec, mulAddr ho hd h2]
    · by_cases hd' : off < 112
      · simp [hd, hd', exec, mulAddr hy (show off - 56 < 56 by omega) h1]
      · simp [hd, hd']
  | _ => rfl

private theorem wp_pointMul {o y : Nat} (ho : o + 56 ≤ 2048) (hy : y + 56 ≤ 2048) (is : List Instr)
    (keep : ∀ i ∈ is, dstOf (placeMul o y i) ≠ some .t2 ∧ dstOf (placeMul o y i) ≠ some .t1 ∧
      dstOf (placeMul o y i) ≠ some .a3)
    {s : State} {Q : State → Prop} (h2 : s.gpr .t2 = s.gpr .a3 + BitVec.ofNat 64 o)
    (h1 : s.gpr .t1 = s.gpr .a3 + BitVec.ofNat 64 y)
    (wp : WP isa (.block (is.map (placeMul o y))) s Q) :
    WP isa (.block (is.map pointMul)) s Q := by
  induction is generalizing s with
  | nil => exact wp
  | cons i is ih =>
    obtain ⟨t, step, rest⟩ := WP.block_cons_iff.mp wp
    have k := keep i List.mem_cons_self
    refine WP.block_cons_iff.mpr ⟨t, (exec_pointMul ho hy h2 h1 i).trans step, ?_⟩
    exact ih (fun j hj => keep j (List.mem_cons_of_mem _ hj))
      (by rw [exec_gpr k.1 step, exec_gpr k.2.2 step, h2])
      (by rw [exec_gpr k.2.1 step, exec_gpr k.2.2 step, h1]) rest

/-- The shared functions' cursor pairs: the chain's products, `[o] = [o] · [y]`,
and its first squares into a new slot, `[o] = [y]²`. -/
private abbrev sqrPairs : List (Nat × Nat) :=
  [(T0, Z2), (T1, T0), (T2, T1), (T3, T2), (T4, T3), (T5, T4), (T6, T5)]

private theorem mulAt (o y : Nat) (hp : (o, y) ∈ mulPairs) :
    (product 0 56 ++ reduce 0).map (placeMul o y) = product o y ++ reduce o ∧
    ((product o y ++ reduce o).all fun i =>
      dstOf i != some .t2 && dstOf i != some .t1 && dstOf i != some .a3) = true := by
  simp only [mulPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    decide +kernel

private theorem sqrAt (o y : Nat) (hp : (o, y) ∈ sqrPairs) :
    (square 56 ++ reduce 0).map (placeMul o y) = square y ++ reduce o ∧
    ((square y ++ reduce o).all fun i =>
      dstOf i != some .t2 && dstOf i != some .t1 && dstOf i != some .a3) = true := by
  simp only [sqrPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> decide +kernel

/-- A template of the pointer-relative code that becomes `code` at the cursors. -/
private theorem wp_placed {o y : Nat} {tmpl code : List Instr} (ob : o + 56 ≤ ACC) (yb : y + 56 ≤ ACC)
    (eq : tmpl.map (placeMul o y) = code)
    (keep : (code.all fun i => dstOf i != some .t2 && dstOf i != some .t1 && dstOf i != some .a3) = true)
    {s : State} {Q : State → Prop}
    (h2 : s.gpr .t2 = s.gpr .a3 + BitVec.ofNat 64 o) (h1 : s.gpr .t1 = s.gpr .a3 + BitVec.ofNat 64 y)
    (wp : WP isa (.block code) s Q) :
    WP isa (.block (tmpl.map pointMul)) s Q := by
  apply wp_pointMul (o := o) (y := y) (by omega_using [ob, show ACC = 952 by rfl])
    (by omega_using [yb, show ACC = 952 by rfl])
  · intro i hi
    have hi' : placeMul o y i ∈ code := eq ▸ List.mem_map.mpr ⟨i, hi, rfl⟩
    have k := List.all_eq_true.mp keep _ hi'
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at k
    exact ⟨k.1.1, k.1.2, k.2⟩
  · exact h2
  · exact h1
  · rw [eq]; exact wp

private theorem sharedMulRun_ok {o y : Nat} {qs : List Nat} {v : Nat → Fe} {s0' : State} {a' : BitVec 64}
    (hp : (o, y) ∈ mulPairs) (hq : Sep8 o qs = true) (ob : o + 56 ≤ ACC) (yb : y + 56 ≤ ACC)
    (ne : o ≠ y) (hx : o ∈ qs) (hy : y ∈ qs) {s : State}
    (h0 : CurE b s0' a' qs v s) (pa : s.gpr .a4 = b + BitVec.ofNat 64 o)
    (pb : s.gpr .a5 = b + BitVec.ofNat 64 y) :
    WP isa sharedMulRun s fun t => Frame (squareFrame b o) s.mem t.mem ∧
      CurE b s0' (b + BitVec.ofNat 64 o) (o :: qs) (upd v o (v o * v y)) t := by
  obtain ⟨c0, h0⟩ := h0
  unfold sharedMulRun
  refine WP.seq (wp_mv fun sT uT => wp_mv fun s1 u1 => WP.block_nil ?_)
  have first := uT.rest (ws := [.t2]) (by decide)
  have keep1 := u1.rest (ws := [.t1]) (by decide)
  have h : Cur b s0' (b + BitVec.ofNat 64 o) (b + BitVec.ofNat 64 y) qs v s1 :=
    ⟨(h0.ctx.of_rest first (by decide)).of_rest keep1 (by decide),
      h0.stp.trans ((Stp.of_rest first (by decide) uT.mem).trans (Stp.of_rest keep1 (by decide) u1.mem)),
      by rw [u1.other _ (by decide), uT.gpr, pa],
      by rw [u1.gpr, uT.other _ (by decide), pb], by rw [u1.mem, uT.mem]; exact h0.slots⟩
  have m1 : s1.mem = s.mem := by rw [u1.mem, uT.mem]
  obtain ⟨eq, keep⟩ := mulAt o y hp
  refine wp_placed ob yb eq keep (by rw [h.t2, h.ctx.a3]) (by rw [h.t1, h.ctx.a3]) ?_
  have e : mul o o y = .block (product o y ++ reduce o) := by simp only [mul, ne, ↓reduceIte]
  rw [← e]
  exact WP.mono (mulSF hq ob hx hy h.ctx h.slots) fun _ ⟨keep, frame, slots⟩ =>
    ⟨m1 ▸ frame, _, h.next keep (frame_FA ob frame) slots⟩

private theorem sharedSqrRun_ok {o y : Nat} {qs : List Nat} {v : Nat → Fe} {s0' : State} {a' : BitVec 64}
    (hp : (o, y) ∈ sqrPairs) (hq : Sep8 o qs = true) (ob : o + 56 ≤ ACC) (yb : y + 56 ≤ ACC)
    (hy : y ∈ qs) {s : State}
    (h0 : CurE b s0' a' qs v s) (pa : s.gpr .a4 = b + BitVec.ofNat 64 o)
    (pb : s.gpr .a5 = b + BitVec.ofNat 64 y) :
    WP isa sharedSqrRun s fun t => Frame (squareFrame b o) s.mem t.mem ∧
      CurE b s0' (b + BitVec.ofNat 64 o) (o :: qs) (upd v o (v y * v y)) t := by
  obtain ⟨c0, h0⟩ := h0
  unfold sharedSqrRun
  refine WP.seq (wp_mv fun sT uT => wp_mv fun s1 u1 => WP.block_nil ?_)
  have first := uT.rest (ws := [.t2]) (by decide)
  have keep1 := u1.rest (ws := [.t1]) (by decide)
  have h : Cur b s0' (b + BitVec.ofNat 64 o) (b + BitVec.ofNat 64 y) qs v s1 :=
    ⟨(h0.ctx.of_rest first (by decide)).of_rest keep1 (by decide),
      h0.stp.trans ((Stp.of_rest first (by decide) uT.mem).trans (Stp.of_rest keep1 (by decide) u1.mem)),
      by rw [u1.other _ (by decide), uT.gpr, pa],
      by rw [u1.gpr, uT.other _ (by decide), pb], by rw [u1.mem, uT.mem]; exact h0.slots⟩
  have m1 : s1.mem = s.mem := by rw [u1.mem, uT.mem]
  obtain ⟨eq, keep⟩ := sqrAt o y hp
  refine wp_placed ob yb eq keep (by rw [h.t2, h.ctx.a3]) (by rw [h.t1, h.ctx.a3]) ?_
  have e : mul o y y = .block (square y ++ reduce o) := by simp only [mul, ↓reduceIte]
  rw [← e]
  exact WP.mono (mulSF hq ob hy hy h.ctx h.slots) fun _ ⟨keep, frame, slots⟩ =>
    ⟨m1 ▸ frame, _, h.next keep (frame_FA ob frame) slots⟩

/-- A call of a shared function on the cursors `o` and `y` (`pairCall`), from
what its body does to the slots. -/
private theorem pairCallAt_ok {sv : Nat} {name : String} {body : Prog isa} {o y : Nat} {qs : List Nat}
    {v : Nat → Fe} {r : Fe} (svb : sv + 56 ≤ ACC) (sva : sv % 8 = 0) (ob : o + 56 ≤ ACC) (yb : y + 56 ≤ ACC)
    (sep : o + 56 ≤ sv ∨ sv + 56 ≤ o) (hR : Sep8 sv qs = true) (noR : sv ∉ qs)
    (run : ∀ {s0' s : State} {a' : BitVec 64}, CurE b s0' a' qs v s → s.gpr .a4 = b + BitVec.ofNat 64 o →
      s.gpr .a5 = b + BitVec.ofNat 64 y →
      WP isa body s fun t => Frame (squareFrame b o) s.mem t.mem ∧
        CurE b s0' (b + BitVec.ofNat 64 o) (o :: qs) (upd v o r) t)
    {s : State} (h : CurE b s0 a qs v s) :
    WP isa (pairCallAt sv name body o y) s (CurE b s0 a (o :: qs) (upd v o r)) := by
  obtain ⟨c, h⟩ := h
  have hA : ACC = 952 := rfl
  unfold pairCallAt
  refine WP.seq (sd_ok h.ctx (by omega_using [svb, sva, hA]) (by omega_using [svb, sva, hA]) fun s2 u2 => ?_)
  have c2 := h.ctx.of_rest (u2.rest []) (by decide)
  refine sd_ok c2 (by omega_using [svb, sva, hA]) (by omega_using [svb, sva, hA]) fun s3 u3 => ?_
  have c3 := c2.of_rest (u3.rest []) (by decide)
  refine wp_addi (by omega_using [ob, show ACC = 952 by rfl]) fun s4 u4 => ?_
  refine wp_addi (by omega_using [yb, show ACC = 952 by rfl]) fun s5 u5 => WP.block_nil ?_
  have c5 := (c3.of_rest (u4.rest (ws := [.a4]) (by decide)) (by decide)).of_rest
    (u5.rest (ws := [.a5]) (by decide)) (by decide)
  have fr2 : Frame (squareFrame b sv) s.mem s2.mem := u2.mem ▸ spillFrame svb (by omega_using [svb, sva, hA]) (by omega_using [svb, sva, hA]) _
  have fr3 : Frame (squareFrame b sv) s2.mem s3.mem := u3.mem ▸ spillFrame svb (by omega_using [svb, sva, hA]) (by omega_using [svb, sva, hA]) _
  have fs := fr2.trans fr3
  have h5 : Frame (squareFrame b sv) s.mem s5.mem := by rw [u5.mem, u4.mem]; exact fs
  have f5 : Frame [VG.Proof.X448.RISCV64.FA b] s.mem s5.mem := frame_FA (o := sv) svb h5
  have slots : SlotsOk s5.callEntry.mem b qs v := fun q hq =>
    slots_after (sep8_sep1 hR) svb h5 h.slots hq (fun e => noR (e ▸ hq))
  have cE : Ctx b s5.callEntry := ⟨c5.a3, c5.al, c5.wr⟩
  have ptr : s5.callEntry.gpr .a4 = b + BitVec.ofNat 64 o := by
    rw [State.callEntry_gpr _ (by decide), u5.other _ (by decide), u4.gpr, c3.a3]
  have ptrY : s5.callEntry.gpr .a5 = b + BitVec.ofNat 64 y := by
    rw [State.callEntry_gpr _ (by decide), u5.gpr, (c3.of_rest (u4.rest (ws := [.a4]) (by decide))
      (by decide)).a3]
  obtain ⟨trace, t, runE, fr, tCount, cur⟩ := run ⟨_, cE, Stp.refl _ _, rfl, rfl, slots⟩ ptr ptrY
  have ra := cur.stp.rest.gpr .ra (by decide)
  have ret : isa.ret s5.callEntry t = some t := by simp only [isa, VG.RISCV64.ret, ra, ↓reduceIte]
  refine WP.seq ⟨_, t, Exec.call (call_callEntry s5) runE ret, ?_⟩
  have loadRA : t.mem.readW (b + BitVec.ofNat 64 (sv + 16)) 64 = s.gpr .ra := by
    rw [read_spill svb sep ob (by omega_using [svb, sva, hA]) (by omega_using [svb, sva, hA]) fr, State.callEntry_mem, u5.mem, u4.mem,
      u3.mem, Mem.readW_writeW_self64, u2.gpr]
  have loadT2 : t.mem.readW (b + BitVec.ofNat 64 (sv + 8)) 64 = a := by
    rw [read_spill svb sep ob (by omega_using [svb, sva, hA]) (by omega_using [svb, sva, hA]) fr, State.callEntry_mem, u5.mem, u4.mem, u3.mem,
      Mem.readW_writeW_sep (Offset.sep b (.inl (by omega_using [svb, sva, hA])) (by omega_using [svb, sva, hA]) (by omega_using [svb, sva, hA])) (by decide),
      u2.mem, Mem.readW_writeW_self64, h.t2]
  refine ld_ok cur.ctx (by omega_using [svb, sva, hA]) (by omega_using [svb, sva, hA]) fun t1 l1 => ?_
  have ct1 := cur.ctx.of_rest (l1.rest (ws := [.ra]) (by decide)) (by decide)
  refine ld_ok ct1 (by omega_using [svb, sva, hA]) (by omega_using [svb, sva, hA]) fun t2 l2 => WP.block_nil ?_
  refine ⟨tCount, ct1.of_rest (l2.rest (ws := [.t2]) (by decide)) (by decide), h.stp.trans ⟨?_, ?_⟩,
    ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro r hr
      by_cases er : r = .ra
      · subst r; rw [l2.other _ (by decide), l1.gpr, loadRA]
      have hlink : r ∉ linkRegs := by cases r <;> simp_all [linkRegs, work]
      have ht2 : r ≠ .t2 := fun e => hr (e ▸ by decide)
      have ha4 : r ≠ .a4 := fun e => hr (e ▸ by decide)
      have ha5 : r ≠ .a5 := fun e => hr (e ▸ by decide)
      rw [l2.other _ ht2, l1.other _ er, cur.stp.rest.gpr _ hr,
        State.callEntry_gpr _ hlink, u5.other _ ha5, u4.other _ ha4, u3.gpr, u2.gpr]
    · rw [l2.rd, l1.rd, cur.stp.rest.rd, State.callEntry_rd, u5.rd, u4.rd, u3.rd, u2.rd]
    · rw [l2.wr, l1.wr, cur.stp.rest.wr, State.callEntry_wr, u5.wr, u4.wr, u3.wr, u2.wr]
    · rw [l2.sp, l1.sp, cur.stp.rest.sp, State.callEntry_sp, u5.sp, u4.sp, u3.sp, u2.sp]
  · rw [l2.mem, l1.mem]; exact f5.trans cur.stp.frame
  · rw [l2.gpr, l1.mem, loadT2]
  · rw [l2.other _ (by decide), l1.other _ (by decide), cur.t1]
  · rw [l2.mem, l1.mem]; exact cur.slots


/-- `pairCallAt_ok`, saving in the dead result slot `R`. -/
private theorem pairCall_ok {name : String} {body : Prog isa} {o y : Nat} {qs : List Nat}
    {v : Nat → Fe} {r : Fe} (ob : o + 56 ≤ ACC) (yb : y + 56 ≤ ACC)
    (sep : o + 56 ≤ R ∨ R + 56 ≤ o) (hR : Sep8 R qs = true) (noR : R ∉ qs)
    (run : ∀ {s0' s : State} {a' : BitVec 64}, CurE b s0' a' qs v s → s.gpr .a4 = b + BitVec.ofNat 64 o →
      s.gpr .a5 = b + BitVec.ofNat 64 y →
      WP isa body s fun t => Frame (squareFrame b o) s.mem t.mem ∧
        CurE b s0' (b + BitVec.ofNat 64 o) (o :: qs) (upd v o r) t)
    {s : State} (h : CurE b s0 a qs v s) :
    WP isa (pairCall name body o y) s (CurE b s0 a (o :: qs) (upd v o r)) :=
  pairCallAt_ok (by decide) (by decide) ob yb sep hR noR run h

/-- `[o] = [o] · [y]` by the shared product, saving in the dead slot `sv`. -/
private theorem mulLoopAt_ok {sv o y : Nat} {qs : List Nat} {v : Nat → Fe}
    (svb : sv + 56 ≤ ACC) (sva : sv % 8 = 0)
    (hp : (o, y) ∈ mulPairs) (hq : Sep8 o qs = true) (ob : o + 56 ≤ ACC) (yb : y + 56 ≤ ACC)
    (ne : o ≠ y) (hx : o ∈ qs) (hy : y ∈ qs) (hR : Sep8 sv qs = true) (noR : sv ∉ qs)
    {s : State} (h : CurE b s0 a qs v s) :
    WP isa (mulLoopAt sv o y) s (CurE b s0 a (o :: qs) (upd v o (v o * v y))) := by
  have sep : o + 56 ≤ sv ∨ sv + 56 ≤ o := by
    rcases (sep1_get (sep8_sep1 hR) hx).1 with e | e | e
    · exact (noR (e ▸ hx)).elim
    · exact .inl e
    · exact .inr e
  exact pairCallAt_ok svb sva ob yb sep hR noR
    (fun h' pa pb => sharedMulRun_ok hp hq ob yb ne hx hy h' pa pb) h

/-- `[o] = [o] · [y]` by the shared product. -/
private theorem mulLoop_ok {o y : Nat} {qs : List Nat} {v : Nat → Fe}
    (hp : (o, y) ∈ mulPairs) (hq : Sep8 o qs = true) (ob : o + 56 ≤ ACC) (yb : y + 56 ≤ ACC)
    (ne : o ≠ y) (hx : o ∈ qs) (hy : y ∈ qs) (hR : Sep8 R qs = true) (noR : R ∉ qs)
    {s : State} (h : CurE b s0 a qs v s) :
    WP isa (mulLoop o y) s (CurE b s0 a (o :: qs) (upd v o (v o * v y))) :=
  mulLoopAt_ok (by decide) (by decide) hp hq ob yb ne hx hy hR noR h

/-- `[o] = [o] · [y]` by the shared product, saving in `sv`, for powers of `z`. -/
theorem mulLoopAtP {sv o y : Nat} {qs : List Nat} {F : Nat → Fe} {z : Fe} {ea eb ee : Nat}
    (svb : sv + 56 ≤ ACC) (sva : sv % 8 = 0)
    (hp : (o, y) ∈ mulPairs) (hq : Sep8 o qs = true) (ob : o + 56 ≤ ACC) (yb : y + 56 ≤ ACC)
    (ne : o ≠ y) (hx : o ∈ qs) (hy : y ∈ qs) (hR : Sep8 sv qs = true) (noR : sv ∉ qs)
    (hFx : F o = VG.Proof.X448.pw z ea) (hFy : F y = VG.Proof.X448.pw z eb) (he : ea + eb = ee)
    {s : State} (h : CurE b s0 a qs F s) :
    WP isa (mulLoopAt sv o y) s (CurE b s0 a (o :: qs) (upd F o (VG.Proof.X448.pw z ee))) :=
  WP.mono (mulLoopAt_ok svb sva hp hq ob yb ne hx hy hR noR h) fun _ ⟨c, h'⟩ =>
    ⟨c, h'.congr (fun _ hq => hq) fun _ _ => by rw [hFx, hFy, VG.Proof.X448.pw_mul, he]⟩

/-- In-place squares by the shared loop, saving in `sv`, for a power of `z`. -/
theorem squareLoopAtP {sv o n : Nat} {qs : List Nat} {F : Nat → Fe} {z : Fe} {ea : Nat}
    (svb : sv + 56 ≤ ACC) (sva : sv % 8 = 0)
    (slot : o ∈ runSlots) (hq : Sep8 o qs = true) (ob : o + 56 ≤ ACC) (hx : o ∈ qs)
    (hR : Sep8 sv qs = true) (noR : sv ∉ qs) (n1 : 1 ≤ n) (nmax : n < 2048)
    (hFx : F o = VG.Proof.X448.pw z ea) {s : State} (h : CurE b s0 a qs F s) :
    WP isa (squareLoopAt sv o n) s
      (CurE b s0 a (o :: qs) (upd F o (VG.Proof.X448.pw z (ea * 2 ^ n)))) :=
  WP.mono (squareLoopAt_ok svb sva slot hq ob hx hR noR n1 nmax h) fun _ ⟨c, h'⟩ =>
    ⟨c, h'.congr (fun _ hq => hq) fun _ _ => by rw [hFx, VG.Proof.X448.sqn_pw]⟩

/-- `[o] = [o] · [y]` by the shared product, for powers of `z`. -/
private theorem mulLoopP {o y : Nat} {qs : List Nat} {F : Nat → Fe} {z : Fe} {ea eb ee : Nat}
    (hp : (o, y) ∈ mulPairs) (hq : Sep8 o qs = true) (ob : o + 56 ≤ ACC) (yb : y + 56 ≤ ACC)
    (ne : o ≠ y) (hx : o ∈ qs) (hy : y ∈ qs) (hR : Sep8 R qs = true) (noR : R ∉ qs)
    (hFx : F o = VG.Proof.X448.pw z ea) (hFy : F y = VG.Proof.X448.pw z eb) (he : ea + eb = ee)
    {s : State} (h : CurE b s0 a qs F s) :
    WP isa (mulLoop o y) s (CurE b s0 a (o :: qs) (upd F o (VG.Proof.X448.pw z ee))) :=
  WP.mono (mulLoop_ok hp hq ob yb ne hx hy hR noR h) fun _ ⟨c, h'⟩ => ⟨c, h'.congr (fun _ hq => hq)
    fun _ _ => by rw [hFx, hFy, VG.Proof.X448.pw_mul, he]⟩

/-- `[o] = [y]²` by the shared square. -/
private theorem sqrTo_ok {o y : Nat} {qs : List Nat} {v : Nat → Fe}
    (hp : (o, y) ∈ sqrPairs) (hq : Sep8 o qs = true) (ob : o + 56 ≤ ACC) (yb : y + 56 ≤ ACC)
    (sep : o + 56 ≤ R ∨ R + 56 ≤ o) (hy : y ∈ qs) (hR : Sep8 R qs = true) (noR : R ∉ qs)
    {s : State} (h : CurE b s0 a qs v s) :
    WP isa (sqrTo o y) s (CurE b s0 a (o :: qs) (upd v o (v y * v y))) :=
  pairCall_ok ob yb sep hR noR (fun h' pa pb => sharedSqrRun_ok hp hq ob yb hy h' pa pb) h

private theorem sqn_one_add (y : Fe) (m : Nat) :
    VG.Proof.X448.sqn (VG.Proof.X448.sqn y 1) m = VG.Proof.X448.sqn y (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [VG.Proof.X448.sqn, ih]; rfl

private theorem squareRun_ok {o x n : Nat} {qs : List Nat} {v : Nat → Fe}
    (n1 : 1 ≤ n) (nmax : n < 2048) (rone : o = R → n = 1)
    (slot : o ≠ R → 1 < n ∨ o = x → o ∈ runSlots) (pair : o ≠ R → o ≠ x → (o, x) ∈ sqrPairs)
    (osep : o ≠ R → (o + 56 ≤ R ∨ R + 56 ≤ o) ∧ Sep8 R [o] = true)
    (hq : Sep8 o qs = true) (ob : o + 56 ≤ ACC) (xb : x + 56 ≤ ACC) (hx : x ∈ qs)
    (hR : Sep8 R qs = true) (noR : R ∉ qs) {s : State} (h : CurE b s0 a qs v s) :
    WP isa (squareRun o x n) s (CurE b s0 a (o :: qs) (upd v o (VG.Proof.X448.sqn (v x) n))) := by
  unfold squareRun
  by_cases oR : o = R
  · obtain rfl := rone oR
    rw [ite_eq_left oR, ite_eq_left rfl]
    exact opMulE hq ob hx hx h
  rw [ite_eq_right oR]
  by_cases ox : o = x
  · subst x
    rw [ite_eq_left rfl]
    exact squareLoop_ok (slot oR (.inr rfl)) hq ob hx hR noR n1 nmax h
  rw [ite_eq_right ox]
  have first := sqrTo_ok (pair oR ox) hq ob xb (osep oR).1 hx hR noR h
  by_cases one : n = 1
  · subst one
    rw [ite_eq_left rfl]
    exact first
  rw [ite_eq_right one]
  have sep : Sep8 R (o :: qs) = true := sep8_cons (osep oR).2 hR
  refine WP.seq (WP.mono first fun t after => ?_)
  refine WP.mono (squareLoop_ok (slot oR (.inl (by omega_using [n1, one]))) (sep8_self hq ob) ob
    List.mem_cons_self sep (by simp [Ne.symm oR, noR]) (by omega_using [n1, one]) (by omega_using [nmax]) after)
    fun u ⟨c, result⟩ => ⟨c, result.congr (fun _ hq => List.mem_cons_of_mem _ hq) fun _ _ => ?_⟩
  rw [upd_upd, upd_self, ← show VG.Proof.X448.sqn (v x) 1 = v x * v x from rfl, sqn_one_add,
    show n - 1 + 1 = n by omega_using [n1]]

private theorem squareRunP {o x n : Nat} {qs : List Nat} {F : Nat → Fe} {z : Fe} {ea : Nat}
    (n1 : 1 ≤ n) (nmax : n < 2048) (rone : o = R → n = 1)
    (slot : o ≠ R → 1 < n ∨ o = x → o ∈ runSlots) (pair : o ≠ R → o ≠ x → (o, x) ∈ sqrPairs)
    (osep : o ≠ R → (o + 56 ≤ R ∨ R + 56 ≤ o) ∧ Sep8 R [o] = true)
    (hq : Sep8 o qs = true) (ob : o + 56 ≤ ACC) (xb : x + 56 ≤ ACC) (hx : x ∈ qs)
    (hR : Sep8 R qs = true) (noR : R ∉ qs) (hFx : F x = VG.Proof.X448.pw z ea)
    {s : State} (h : CurE b s0 a qs F s) :
    WP isa (squareRun o x n) s
      (CurE b s0 a (o :: qs) (upd F o (VG.Proof.X448.pw z (ea * 2 ^ n)))) :=
  WP.mono (squareRun_ok n1 nmax rone slot pair osep hq ob xb hx hR noR h) fun _ ⟨c, h'⟩ =>
    ⟨c, h'.congr (fun _ hq => hq) fun _ _ => by rw [hFx, VG.Proof.X448.sqn_pw]⟩

/-! ## The chain

Each slot of the chain holds a power `pw z e` of `z`, its exponent a closed
expression, so that each step reads its operands' exponents off the
previous slots (`look`) and the exponents are checked by `decide`. -/

/-- `[o] = [x] · [y]` for powers of `z`. -/
theorem opMulP {o x y : Nat} {qs : List Nat} {F : Nat → Fe} {z : Fe} {ea eb ee : Nat}
    (hq : Sep8 o qs = true) (ho : o + 56 ≤ ACC) (hx : x ∈ qs) (hy : y ∈ qs)
    (hFx : F x = VG.Proof.X448.pw z ea) (hFy : F y = VG.Proof.X448.pw z eb) (he : ea + eb = ee)
    {s : State} (h : CurE b s0 a qs F s) :
    WP isa (mul o x y) s (CurE b s0 a (o :: qs) (upd F o (VG.Proof.X448.pw z ee))) :=
  WP.mono (opMulE hq ho hx hy h) fun _ ⟨c, h'⟩ => ⟨c, h'.congr (fun _ hq => hq) fun _ _ => by
    rw [hFx, hFy, VG.Proof.X448.pw_mul, he]⟩

/-- `[o] = [x]^(2^n)` for a power of `z`. -/
theorem sqnP {o x n : Nat} {qs : List Nat} {F : Nat → Fe} {z : Fe} {ea : Nat} (hn1 : 1 ≤ n)
    (hn : n ≤ 2048) (hq : Sep8 o qs = true) (ho : o + 56 ≤ ACC) (hx : x ∈ qs)
    (hFx : F x = VG.Proof.X448.pw z ea) {s : State} (h : CurE b s0 a qs F s) :
    WP isa (Impl.X448.RISCV64.R64.sqn o x n) s
      (CurE b s0 a (o :: qs) (upd F o (VG.Proof.X448.pw z (ea * 2 ^ n)))) :=
  WP.mono (sqn_ok hn1 hn hq ho hx h) fun _ ⟨c, h'⟩ => ⟨c, h'.congr (fun _ hq => hq) fun _ _ => by
    rw [hFx, VG.Proof.X448.sqn_pw]⟩

/-- The elements after `chain223 Z2`: `z^(2²²³ - 1)` in `R` and
`z^(2²²² - 1)` in `T6`, for `z` in `Z2`. -/
def chainV (v : Nat → Fe) : Nat → Fe :=
  upd (upd v T6 (VG.Proof.X448.pw (v Z2) (2 ^ 222 - 1))) R (VG.Proof.X448.pw (v Z2) (2 ^ 223 - 1))

/-- A slot's element, read through the updates of literal slots. -/
macro "look" : tactic => `(tactic| simp (disch := decide) only [chainV, upd_self, upd_of_ne])

private theorem noSpillAtCons {q : Nat} {qs : List Nat}
    (ne : R ≠ q) (rest : R ∉ qs) : R ∉ q :: qs := by
  simp [ne, rest]

/-- The fixed temporary slots in front of `qs` exclude the spill slot. -/
macro "noSpill" : tactic =>
  `(tactic| repeat (first | with_reducible assumption | refine noSpillAtCons (by decide) ?_))

theorem chain223_ok {qs : List Nat} {v : Nat → Fe} (hR : Sep8 R qs = true) (noR : R ∉ qs) (hZ : Z2 ∈ qs)
    (hT : TempsOk qs = true) {s : State} (h : CurE b s0 a qs v s) :
    WP isa (chain223 Z2) s (CurE b s0 a (R :: T6 :: qs) (chainV v)) := by
  obtain ⟨q0, n0⟩ := temps_get hT (t := T0) (by decide)
  obtain ⟨q1, n1⟩ := temps_get hT (t := T1) (by decide)
  obtain ⟨q2, n2⟩ := temps_get hT (t := T2) (by decide)
  obtain ⟨q3, n3⟩ := temps_get hT (t := T3) (by decide)
  obtain ⟨q4, n4⟩ := temps_get hT (t := T4) (by decide)
  obtain ⟨q5, n5⟩ := temps_get hT (t := T5) (by decide)
  obtain ⟨q6, n6⟩ := temps_get hT (t := T6) (by decide)
  -- `z` as the power `z^1` in its slot.
  have hZ0 : Z2 ∈ Z2 :: qs := List.mem_cons_self
  obtain h0 : CurE b s0 a (Z2 :: qs) (upd v Z2 (VG.Proof.X448.pw (v Z2) 1)) s :=
    let ⟨c, h⟩ := h
    ⟨c, h.congr (fun q hq => by
      simp only [List.mem_cons] at hq; rcases hq with rfl | hq
      · exact hZ
      · exact hq) fun q _ => by
      by_cases e : q = Z2
      · subst e; rw [upd_self, VG.Proof.X448.pw_one]
      · rw [upd_of_ne _ _ e]⟩
  obtain hRZ : Sep8 R (Z2 :: qs) = true := sep8_cons (by decide) hR
  obtain g0 : Sep8 T0 (Z2 :: qs) = true := sep8_cons (by decide) q0
  obtain g1 : Sep8 T1 (Z2 :: qs) = true := sep8_cons (by decide) q1
  obtain g2 : Sep8 T2 (Z2 :: qs) = true := sep8_cons (by decide) q2
  obtain g3 : Sep8 T3 (Z2 :: qs) = true := sep8_cons (by decide) q3
  obtain g4 : Sep8 T4 (Z2 :: qs) = true := sep8_cons (by decide) q4
  obtain g5 : Sep8 T5 (Z2 :: qs) = true := sep8_cons (by decide) q5
  obtain g6 : Sep8 T6 (Z2 :: qs) = true := sep8_cons (by decide) q6
  unfold chain223
  refine WP.seq (WP.mono (squareRunP (z := v Z2) (ea := 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by sep8) (by decide) (by decide) hZ0 (by sep8) (by noSpill) (by look) h0) fun s1 h1 => ?_)
  refine WP.seq (WP.mono (mulLoopP (z := v Z2) (ea := 1 * 2 ^ 1) (eb := 1) (ee := 2 ^ 2 - 1) (by decide) (by sep8) (by decide) (by decide) (by decide) (by simp) (by simp [hZ0]) (by sep8) (by noSpill)
    (by look) (by look) (by decide) h1) fun s2 h2 => ?_)
  refine WP.seq (WP.mono (squareRunP (z := v Z2) (ea := 2 ^ 2 - 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by sep8) (by decide) (by decide) (by simp) (by sep8) (by noSpill) (by look) h2) fun s3 h3 => ?_)
  refine WP.seq (WP.mono (mulLoopP (z := v Z2) (ea := (2 ^ 2 - 1) * 2 ^ 2) (eb := 2 ^ 2 - 1) (ee := 2 ^ 4 - 1) (by decide) (by sep8) (by decide) (by decide) (by decide) (by simp) (by simp) (by sep8) (by noSpill)
    (by look) (by look) (by decide) h3) fun s4 h4 => ?_)
  refine WP.seq (WP.mono (squareRunP (z := v Z2) (ea := 2 ^ 4 - 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by sep8) (by decide) (by decide) (by simp) (by sep8) (by noSpill) (by look) h4) fun s5 h5 => ?_)
  refine WP.seq (WP.mono (mulLoopP (z := v Z2) (ea := (2 ^ 4 - 1) * 2 ^ 4) (eb := 2 ^ 4 - 1) (ee := 2 ^ 8 - 1) (by decide) (by sep8) (by decide) (by decide) (by decide) (by simp) (by simp) (by sep8) (by noSpill)
    (by look) (by look) (by decide) h5) fun s6 h6 => ?_)
  refine WP.seq (WP.mono (squareRunP (z := v Z2) (ea := 2 ^ 8 - 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by sep8) (by decide) (by decide) (by simp) (by sep8) (by noSpill) (by look) h6) fun s7 h7 => ?_)
  refine WP.seq (WP.mono (mulLoopP (z := v Z2) (ea := (2 ^ 8 - 1) * 2 ^ 8) (eb := 2 ^ 8 - 1) (ee := 2 ^ 16 - 1) (by decide) (by sep8) (by decide) (by decide) (by decide) (by simp) (by simp) (by sep8) (by noSpill)
    (by look) (by look) (by decide) h7) fun s8 h8 => ?_)
  refine WP.seq (WP.mono (squareRunP (z := v Z2) (ea := 2 ^ 16 - 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by sep8) (by decide) (by decide) (by simp) (by sep8) (by noSpill) (by look) h8) fun s9 h9 => ?_)
  refine WP.seq (WP.mono (mulLoopP (z := v Z2) (ea := (2 ^ 16 - 1) * 2 ^ 16) (eb := 2 ^ 16 - 1) (ee := 2 ^ 32 - 1) (by decide) (by sep8) (by decide) (by decide) (by decide) (by simp) (by simp) (by sep8) (by noSpill)
    (by look) (by look) (by decide) h9) fun s10 h10 => ?_)
  refine WP.seq (WP.mono (squareRunP (z := v Z2) (ea := 2 ^ 32 - 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by sep8) (by decide) (by decide) (by simp) (by sep8) (by noSpill) (by look) h10) fun s11 h11 => ?_)
  refine WP.seq (WP.mono (mulLoopP (z := v Z2) (ea := (2 ^ 32 - 1) * 2 ^ 32) (eb := 2 ^ 32 - 1) (ee := 2 ^ 64 - 1) (by decide) (by sep8) (by decide) (by decide) (by decide) (by simp) (by simp) (by sep8) (by noSpill)
    (by look) (by look) (by decide) h11) fun s12 h12 => ?_)
  refine WP.seq (WP.mono (squareRunP (z := v Z2) (ea := 2 ^ 64 - 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by sep8) (by decide) (by decide) (by simp) (by sep8) (by noSpill) (by look) h12) fun s13 h13 => ?_)
  refine WP.seq (WP.mono (mulLoopP (z := v Z2) (ea := (2 ^ 64 - 1) * 2 ^ 64) (eb := 2 ^ 64 - 1) (ee := 2 ^ 128 - 1) (by decide) (by sep8) (by decide) (by decide) (by decide) (by simp) (by simp) (by sep8) (by noSpill)
    (by look) (by look) (by decide) h13) fun s14 h14 => ?_)
  refine WP.seq (WP.mono (squareRunP (z := v Z2) (ea := 2 ^ 128 - 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by sep8) (by decide) (by decide) (by simp) (by sep8) (by noSpill) (by look) h14) fun s15 h15 => ?_)
  refine WP.seq (WP.mono (mulLoopP (z := v Z2) (ea := (2 ^ 128 - 1) * 2 ^ 64) (eb := 2 ^ 64 - 1) (ee := 2 ^ 192 - 1) (by decide) (by sep8) (by decide) (by decide) (by decide) (by simp) (by simp) (by sep8) (by noSpill)
    (by look) (by look) (by decide) h15) fun s16 h16 => ?_)
  refine WP.seq (WP.mono (squareRunP (z := v Z2) (ea := 2 ^ 192 - 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by sep8) (by decide) (by decide) (by simp) (by sep8) (by noSpill) (by look) h16) fun s17 h17 => ?_)
  refine WP.seq (WP.mono (mulLoopP (z := v Z2) (ea := (2 ^ 192 - 1) * 2 ^ 16) (eb := 2 ^ 16 - 1) (ee := 2 ^ 208 - 1) (by decide) (by sep8) (by decide) (by decide) (by decide) (by simp) (by simp) (by sep8) (by noSpill)
    (by look) (by look) (by decide) h17) fun s18 h18 => ?_)
  refine WP.seq (WP.mono (squareRunP (z := v Z2) (ea := 2 ^ 208 - 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by sep8) (by decide) (by decide) (by simp) (by sep8) (by noSpill) (by look) h18) fun s19 h19 => ?_)
  refine WP.seq (WP.mono (mulLoopP (z := v Z2) (ea := (2 ^ 208 - 1) * 2 ^ 8) (eb := 2 ^ 8 - 1) (ee := 2 ^ 216 - 1) (by decide) (by sep8) (by decide) (by decide) (by decide) (by simp) (by simp) (by sep8) (by noSpill)
    (by look) (by look) (by decide) h19) fun s20 h20 => ?_)
  refine WP.seq (WP.mono (squareRunP (z := v Z2) (ea := 2 ^ 216 - 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by sep8) (by decide) (by decide) (by simp) (by sep8) (by noSpill) (by look) h20) fun s21 h21 => ?_)
  refine WP.seq (WP.mono (mulLoopP (z := v Z2) (ea := (2 ^ 216 - 1) * 2 ^ 4) (eb := 2 ^ 4 - 1) (ee := 2 ^ 220 - 1) (by decide) (by sep8) (by decide) (by decide) (by decide) (by simp) (by simp) (by sep8) (by noSpill)
    (by look) (by look) (by decide) h21) fun s22 h22 => ?_)
  refine WP.seq (WP.mono (squareRunP (z := v Z2) (ea := 2 ^ 220 - 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by sep8) (by decide) (by decide) (by simp) (by sep8) (by noSpill) (by look) h22) fun s23 h23 => ?_)
  refine WP.seq (WP.mono (mulLoopP (z := v Z2) (ea := (2 ^ 220 - 1) * 2 ^ 2) (eb := 2 ^ 2 - 1) (ee := 2 ^ 222 - 1) (by decide) (by sep8) (by decide) (by decide) (by decide) (by simp) (by simp) (by sep8) (by noSpill)
    (by look) (by look) (by decide) h23) fun s24 h24 => ?_)
  refine WP.seq (WP.mono (squareRunP (z := v Z2) (ea := 2 ^ 222 - 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by sep8) (by decide) (by decide) (by simp) (by sep8) (by noSpill) (by look) h24) fun s25 h25 => ?_)
  refine WP.mono (opMulP (z := v Z2) (ea := (2 ^ 222 - 1) * 2 ^ 1) (eb := 1) (ee := 2 ^ 223 - 1) (by sep8) (by decide) (by simp) (by simp [hZ0])
    (by look) (by look) (by decide) h25) fun s26 ⟨c26, h26⟩ => ⟨c26,
    h26.congr (fun q hq => ?_) fun q hq => ?_⟩
  · simp only [List.mem_cons] at hq ⊢
    rcases hq with rfl | rfl | hq
    · exact .inl rfl
    · simp
    · simp [hq]
  · simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | hq
    · simp (disch := decide) only [chainV, upd_self]
    · simp (disch := decide) only [chainV, upd_self, upd_of_ne]
    · have e0 : q ≠ T0 := fun e => n0 (e ▸ hq)
      obtain e1 : q ≠ T1 := fun e => n1 (e ▸ hq)
      obtain e2 : q ≠ T2 := fun e => n2 (e ▸ hq)
      obtain e3 : q ≠ T3 := fun e => n3 (e ▸ hq)
      obtain e4 : q ≠ T4 := fun e => n4 (e ▸ hq)
      obtain e5 : q ≠ T5 := fun e => n5 (e ▸ hq)
      obtain e6 : q ≠ T6 := fun e => n6 (e ▸ hq)
      by_cases eR : q = R
      · subst eR
        simp (disch := decide) only [chainV, upd_self]
      · simp only [chainV, upd_of_ne _ _ e0, upd_of_ne _ _ e1, upd_of_ne _ _ e2, upd_of_ne _ _ e3,
          upd_of_ne _ _ e4, upd_of_ne _ _ e5, upd_of_ne _ _ e6, upd_of_ne _ _ eR]
        by_cases eZ : q = Z2
        · subst eZ; rw [upd_self, VG.Proof.X448.pw_one]
        · rw [upd_of_ne _ _ eZ]

/-- The shared chain restores `ra`, keeps the field frame, and carries the
saved return address in the caller-saved register `t2`. -/
theorem chain223Call_ok {qs : List Nat} {v : Nat → Fe} {s : State}
    (hR : Sep8 R qs = true) (noR : R ∉ qs) (hZ : Z2 ∈ qs) (hT : TempsOk qs = true)
    (h : CurE b s0 a qs v s) :
    WP isa chain223Call s (CurE b s0 (s.gpr .ra) (R :: T6 :: qs) (chainV v)) := by
  obtain ⟨c, h⟩ := h
  unfold chain223Call
  refine WP.seq (sd_ok h.ctx (by decide) (by decide) fun s1 u1 => WP.block_nil ?_)
  obtain hc1 : Ctx b s1 := h.ctx.of_rest (u1.rest []) (by decide)
  obtain fs : Frame [⟨b + BitVec.ofNat 64 ACC, 8⟩] s.mem s1.mem := by
    rw [u1.mem]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (by simp [Region.Contains])
  obtain f1 : Frame [VG.Proof.X448.RISCV64.FA b] s.mem s1.mem :=
    fs.sub fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (by decide)⟩
  have hACC : ACC = 952 := rfl
  obtain sl1 : SlotsOk s1.mem b qs v := by
    intro q hq
    obtain hb := (sep1_get (sep8_sep1 hR) hq).2.1
    obtain e := VG.Proof.X448.RISCV64.limb_frame fs (o := q) fun r hr k hk => by
      rw [List.mem_singleton.mp hr]
      exact Offset.disjoint b (.inl (by omega_using [hb, hk]))
        (by omega_using [hb, hk, hACC]) (by decide)
    rw [FS, VG.Proof.X448.RISCV64.V, val32_congr e]
    exact h.slots q hq
  obtain hcE : Ctx b s1.callEntry := ⟨hc1.a3, hc1.al, hc1.wr⟩
  obtain body : WP isa chain223Shared s1.callEntry fun t =>
      CurE b s1.callEntry (s.gpr .ra) (R :: T6 :: qs) (chainV v) t := by
    unfold chain223Shared
    refine WP.seq (ld_ok hcE (by decide) (by decide) fun s2 u2 => WP.block_nil ?_)
    obtain ht2 : s2.gpr .t2 = s.gpr .ra := by
      rw [u2.gpr, State.callEntry_mem, u1.mem, Mem.readW_writeW_self64]
    obtain hc2 := hcE.of_rest (u2.rest (ws := [.t2]) (by decide)) (by decide)
    exact chain223_ok hR noR hZ hT ⟨_, hc2,
      Stp.of_rest (u2.rest (ws := [.t2]) (by decide)) (by decide) u2.mem,
      ht2, rfl, by rw [u2.mem, State.callEntry_mem]; exact sl1⟩
  obtain ⟨tr, s3, he, c3, h3⟩ := body
  obtain hra := h3.stp.rest.gpr .ra (by decide)
  obtain hret : isa.ret s1.callEntry s3 = some s3 := by
    simp only [isa, ret, hra, ↓reduceIte]
  refine WP.seq ⟨_, s3, Exec.call (call_callEntry s1) he hret, ?_⟩
  refine wp_addi (by decide) fun s4 u4 => WP.block_nil ⟨c3, h3.ctx.of_rest
    (u4.rest (ws := [.ra]) (by decide)) (by decide), ?_, ?_, ?_, ?_⟩
  · refine h.stp.trans ⟨⟨?_, u4.rd.trans (h3.stp.rest.rd.trans u1.rd),
        u4.wr.trans (h3.stp.rest.wr.trans u1.wr),
        u4.sp.trans (h3.stp.rest.sp.trans u1.sp)⟩, ?_⟩
    · intro r hr
      by_cases er : r = .ra
      · subst r; rw [u4.gpr, h3.t2, BitVec.add_zero]
      · rw [u4.other r er, h3.stp.rest.gpr r hr,
          State.callEntry_gpr s1 (by cases r <;> simp_all [work, linkRegs]), u1.gpr]
    · rw [u4.mem]; exact f1.trans h3.stp.frame
  · rw [u4.other _ (by decide)]; exact h3.t2
  · rw [u4.other _ (by decide)]; exact h3.t1
  · rw [u4.mem]; exact h3.slots

theorem notMemCons {q p : Nat} {qs : List Nat} (ne : q ≠ p) (rest : q ∉ qs) : q ∉ p :: qs := by
  simp [ne, rest]

/-- `T0`, where the inversion's tail saves its registers, is in none of the slots kept. -/
macro "noT0" : tactic =>
  `(tactic| repeat (first | with_reducible assumption | refine notMemCons (by decide) ?_))

/-- The exponent of the inversion's chain. -/
theorem inv_exp : (2 ^ 223 - 1) * 2 ^ 225 + ((2 ^ 222 - 1) * 2 ^ 2 + 1) = P - 2 := by decide +kernel

/-- The slots other than `R`, whose element the chain overwrites. -/
theorem drop_R {qs : List Nat} (hq : Sep8 R qs = true) (hT : TempsOk qs = true) {a : BitVec 64}
    {v : Nat → Fe} {s : State} (hc : Ctx b s) (hS : ∀ q ∈ qs, q ≠ R → FS s.mem b q = v q)
    (h0 : s.gpr .t2 = a) :
    Sep8 R (qs.filter (· ≠ R)) = true ∧ TempsOk (qs.filter (· ≠ R)) = true ∧
      CurE b s a (qs.filter (· ≠ R)) v s := by
  -- `R`'s element is whatever is there; the chain overwrites it.
  obtain hC : CurE b s a (qs.filter (· ≠ R)) v s :=
    ⟨_, hc, Stp.refl _ _, h0, rfl, fun q hq => by
      simp only [List.mem_filter, decide_eq_true_eq] at hq; exact hS q hq.1 hq.2⟩
  obtain hfR : Sep8 R (qs.filter (· ≠ R)) = true := by
    simp only [Sep8, Sep1, Bool.and_eq_true, List.all_eq_true] at hq ⊢
    exact ⟨⟨⟨hq.1.1.1, fun q hq' => hq.1.1.2 q (List.mem_filter.mp hq').1⟩, hq.1.2⟩,
      fun q hq' => hq.2 q (List.mem_filter.mp hq').1⟩
  obtain hfT : TempsOk (qs.filter (· ≠ R)) = true := by
    refine List.all_eq_true.mpr fun t ht => ?_
    obtain ⟨h1, h2⟩ := temps_get hT ht
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, ?_⟩
    · simp only [Sep8, Sep1, Bool.and_eq_true, List.all_eq_true] at h1 ⊢
      exact ⟨⟨⟨h1.1.1.1, fun q hq' => h1.1.1.2 q (List.mem_filter.mp hq').1⟩, h1.1.2⟩,
        fun q hq' => h1.2 q (List.mem_filter.mp hq').1⟩
    · rw [Bool.eq_false_iff]
      intro hc
      exact h2 (List.mem_filter.mp (List.contains_iff_mem.mp hc)).1
  exact ⟨hfR, hfT, hC⟩

/-- The inversion of the element at `Z2` into `R`, keeping the slots `qs`
other than `R` (which may be any slots separate from `R` and the chain's
temporaries). -/
theorem invertQ_ok {qs : List Nat} (hq : Sep8 R qs = true) (hZ : Z2 ∈ qs)
    (hT : TempsOk qs = true) {a : BitVec 64} {v : Nat → Fe} {s : State} (hc : Ctx b s)
    (hS : ∀ q ∈ qs, q ≠ R → FS s.mem b q = v q) (h0 : s.gpr .t2 = a) :
    WP isa Impl.X448.RISCV64.R64.invert s fun s' => Stp b s s' ∧ Ctx b s' ∧
      SlotsOk s'.mem b qs (upd v R (VG.Proof.X448.pw (v Z2) (P - 2))) := by
  obtain hZR : Z2 ≠ R := by decide
  obtain ⟨hfR, hfT, hC⟩ := drop_R hq hT hc hS h0
  obtain hZf : Z2 ∈ qs.filter (· ≠ R) := by simp [hZ, hZR]
  obtain ⟨f6, _⟩ := temps_get hfT (t := T6) (by decide)
  obtain ⟨f0, n0⟩ := temps_get hfT (t := T0) (by decide)
  unfold Impl.X448.RISCV64.R64.invert invTail
  refine WP.seq (WP.mono (chain223Call_ok hfR (by simp) hZf hfT hC) fun s1 h1 => ?_)
  refine WP.seq (WP.mono (squareLoopAtP (z := v Z2) (ea := 2 ^ 223 - 1) (by decide) (by decide)
    (by decide) (by sep8) (by decide) (by simp) (by sep8) (by noT0) (by decide) (by decide) (by look) h1)
    fun s2 h2 => ?_)
  refine WP.seq (WP.mono (squareLoopAtP (z := v Z2) (ea := 2 ^ 222 - 1) (by decide) (by decide)
    (by decide) (by sep8) (by decide) (by simp) (by sep8) (by noT0) (by decide) (by decide) (by look) h2)
    fun s3 h3 => ?_)
  refine WP.seq (WP.mono (mulLoopAtP (z := v Z2) (ea := (2 ^ 222 - 1) * 2 ^ 2) (eb := 1)
    (ee := (2 ^ 222 - 1) * 2 ^ 2 + 1) (by decide) (by decide) (by decide) (by sep8) (by decide)
    (by decide) (by decide) (by simp)
    (by repeat (first | exact hZf | apply List.mem_cons_of_mem)) (by sep8) (by noT0)
    (by look) (by look; exact (VG.Proof.X448.pw_one _).symm) rfl h3) fun s4 h4 => ?_)
  refine WP.mono (mulLoopAtP (z := v Z2) (ea := (2 ^ 223 - 1) * 2 ^ 225)
    (eb := (2 ^ 222 - 1) * 2 ^ 2 + 1) (ee := P - 2) (by decide) (by decide) (by decide) (by sep8)
    (by decide) (by decide) (by decide) (by simp) (by simp) (by sep8) (by noT0)
    (by look) (by look) inv_exp h4) fun s5 ⟨c5, h5⟩ => ⟨h5.stp, h5.ctx, fun q hq => ?_⟩
  by_cases eR : q = R
  · subst eR
    rw [h5.slots _ List.mem_cons_self, upd_self, upd_self]
  · have hq' : q ∈ qs.filter (· ≠ R) := by simp [hq, eR]
    obtain e6 : q ≠ T6 := fun e => (temps_get hT (t := T6) (by decide)).2 (e ▸ hq)
    rw [h5.slots q (by repeat (first | exact hq' | apply List.mem_cons_of_mem)), upd_of_ne _ _ eR]
    simp only [chainV, upd_of_ne _ _ e6, upd_of_ne _ _ eR]

/-- The inversion in X448: `z` at `Z2`, and `x2` at `X2` kept. -/
theorem invert_ok {a : BitVec 64} {v : Nat → Fe} {s : State} (hc : Ctx b s)
    (hS : SlotsOk s.mem b [Z2, X2] v) (h0 : s.gpr .t2 = a) :
    WP isa Impl.X448.RISCV64.R64.invert s fun s' => Stp b s s' ∧ Ctx b s' ∧
      SlotsOk s'.mem b IQ (upd v R (VG.Proof.X448.pw (v Z2) (P - 2))) :=
  invertQ_ok (by decide) (by decide) (by decide) hc (fun q hq hqR => hS q (by
    simp only [IQ, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide
    · exact absurd rfl hqR
    · decide)) h0

end

end

end VG.Proof.X448.RISCV64.R64
