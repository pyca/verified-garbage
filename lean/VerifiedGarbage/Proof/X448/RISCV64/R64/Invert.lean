module

import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.X448.RISCV64.R64.Ladder
import VerifiedGarbage.Proof.X448.RISCV64.R64.Call
public import VerifiedGarbage.Proof.X448.Invert
public import VerifiedGarbage.Proof.X448.RISCV64.Invert
import VerifiedGarbage.Proof.X25519.RISCV64.Instr
import VerifiedGarbage.Proof.Framework.RISCV64.Call
import VerifiedGarbage.Proof.Framework.Offset

/-!
# X448 on RISC-V, 64-bit limbs: the inversion

`invert` of `Impl/X448/RISCV64/R64.lean` computes `z^(p-2)` into `R` for the
element `z` at `Z2` by the addition chain of `Proof/X448/Invert.lean`
(`invertQ_ok`): runs of squarings by one shared loop (`squareLoopAt_ok`),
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

/-! ## Runs of squarings -/

/-- The loop of squarings of `o` from `sL`, before the iteration that leaves `m - 1`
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

private abbrev squareFrame (b : Addr) (o : Nat) : List Region :=
  [⟨b + BitVec.ofNat 64 o, 56⟩, ⟨b + BitVec.ofNat 64 ACC, 112⟩]

private theorem sharedStep_ok {o n : Nat} {qs : List Nat} {v : Nat → Fe} {y : Fe}
    (hq : Sep8 o qs = true) (ho : o + 56 ≤ ACC)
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
  refine wp_squareAt (o := o) (by omega_using [ho, show ACC = 952 by rfl]) (by rw [u1.other _ (by decide), hp, h1.ctx.a3]) ?_
  refine WP.mono (mulSF (sep8_self hq ho) ho List.mem_cons_self List.mem_cons_self h1.ctx h1.slots)
    fun t ⟨keep, frame, slots⟩ => ⟨?_, u1.mem ▸ frame⟩
  refine (h1.next keep (frame_FA ho frame) slots).congr (fun _ hq => List.mem_cons_of_mem _ hq) fun _ _ => ?_
  rw [upd_upd, upd_self, show n - (m - 1) = n - m + 1 by omega_using [hm, hmn]]
  rfl

private theorem sharedSquareRun_ok {o n : Nat} {qs : List Nat} {v : Nat → Fe}
    (hq : Sep8 o qs = true) (ho : o + 56 ≤ ACC) (hx : o ∈ qs)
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
  refine WP.mono (sharedStep_ok hq ho hm hmn nmax cur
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

/-- A slot kept is apart from the dead slot `sv`. -/
theorem sep_sv {sv o : Nat} {qs : List Nat} (hR : Sep8 sv qs = true) (hx : o ∈ qs) (noR : sv ∉ qs) :
    o + 56 ≤ sv ∨ sv + 56 ≤ o := by
  rcases (sep1_get (sep8_sep1 hR) hx).1 with e | e | e
  · exact (noR (e ▸ hx)).elim
  · exact .inl e
  · exact .inr e

theorem squareLoopAt_ok {sv o n : Nat} {qs : List Nat} {v : Nat → Fe}
    (svb : sv + 56 ≤ ACC) (sva : sv % 8 = 0)
    (hq : Sep8 o qs = true) (ob : o + 56 ≤ ACC) (hx : o ∈ qs)
    (hR : Sep8 sv qs = true) (noR : sv ∉ qs) (n1 : 1 ≤ n) (nmax : n < 2048)
    {s : State} (h : CurE b s0 a qs v s) :
    WP isa (squareLoopAt sv o n) s (CurE b s0 a (o :: qs) (upd v o (VG.Proof.X448.sqn (v o) n))) := by
  obtain ⟨c, h⟩ := h
  have hA : ACC = 952 := rfl
  have sep := sep_sv hR hx noR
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
  obtain ⟨trace, t, run, fr, tCount, cur⟩ := sharedSquareRun_ok hq ob hx n1 nmax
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


/-! ## Products by calls -/

/-- `[o] = [x] · [y]` by a call, saving in the dead slot `sv`. -/
theorem mulAt_ok {sv o x y : Nat} {qs : List Nat} {v : Nat → Fe}
    (svb : sv + 56 ≤ ACC) (sva : sv % 8 = 0)
    (hq : Sep8 o qs = true) (ob : o + 56 ≤ ACC) (hx : x ∈ qs) (hy : y ∈ qs)
    (sep : o + 56 ≤ sv ∨ sv + 56 ≤ o) (hR : Sep8 sv qs = true) (noR : sv ∉ qs)
    {s : State} (h : CurE b s0 a qs v s) :
    WP isa (mulAt sv o x y) s (CurE b s0 a (o :: qs) (upd v o (v x * v y))) := by
  obtain ⟨c, h⟩ := h
  have hA : ACC = 952 := rfl
  unfold mulAt
  refine WP.seq (sd_ok h.ctx (by omega_using [svb, sva, hA]) (by omega_using [svb, sva, hA]) fun s2 u2 => ?_)
  have c2 := h.ctx.of_rest (u2.rest []) (by decide)
  refine sd_ok c2 (by omega_using [svb, sva, hA]) (by omega_using [svb, sva, hA]) fun s3 u3 => WP.block_nil ?_
  have c3 := c2.of_rest (u3.rest []) (by decide)
  have fr2 : Frame (squareFrame b sv) s.mem s2.mem := u2.mem ▸ spillFrame svb (by omega_using [svb, sva, hA]) (by omega_using [svb, sva, hA]) _
  have fr3 : Frame (squareFrame b sv) s2.mem s3.mem := u3.mem ▸ spillFrame svb (by omega_using [svb, sva, hA]) (by omega_using [svb, sva, hA]) _
  have fs := fr2.trans fr3
  have r3 := (u2.rest (ws := [])).trans (u3.rest [])
  have slots : SlotsOk s3.mem b qs v := fun q hq =>
    slots_after (sep8_sep1 hR) svb fs h.slots hq (fun e => noR (e ▸ hq))
  refine WP.seq (WP.mono (mulCSF hq ob hx hy c3 slots) fun t ⟨rt, fr, st⟩ => ?_)
  have ct := c3.of_rest rt (by decide)
  have loadRA : t.mem.readW (b + BitVec.ofNat 64 (sv + 16)) 64 = s.gpr .ra := by
    rw [read_spill svb sep ob (by omega_using [svb, sva, hA]) (by omega_using [svb, sva, hA]) fr,
      u3.mem, Mem.readW_writeW_self64, u2.gpr]
  have loadT2 : t.mem.readW (b + BitVec.ofNat 64 (sv + 8)) 64 = a := by
    rw [read_spill svb sep ob (by omega_using [svb, sva, hA]) (by omega_using [svb, sva, hA]) fr, u3.mem,
      Mem.readW_writeW_sep (Offset.sep b (.inl (by omega_using [svb, sva, hA])) (by omega_using [svb, sva, hA]) (by omega_using [svb, sva, hA])) (by decide),
      u2.mem, Mem.readW_writeW_self64, h.t2]
  refine ld_ok ct (by omega_using [svb, sva, hA]) (by omega_using [svb, sva, hA]) fun t1 l1 => ?_
  have ct1 := ct.of_rest (l1.rest (ws := [.ra]) (by decide)) (by decide)
  refine ld_ok ct1 (by omega_using [svb, sva, hA]) (by omega_using [svb, sva, hA]) fun t2 l2 => WP.block_nil ?_
  have ct2 := ct1.of_rest (l2.rest (ws := [.t2]) (by decide)) (by decide)
  have all : Rest (.ra :: work) s t2 := (r3.mono (by simp)).trans ((rt.mono (by decide)).trans
    ((l1.rest (by decide)).trans (l2.rest (by decide))))
  refine ⟨t2.gpr .t1, ct2, h.stp.trans ⟨⟨fun r hr => ?_, all.rd, all.wr, all.sp⟩, ?_⟩, ?_, rfl, ?_⟩
  · by_cases er : r = .ra
    · subst r; rw [l2.other _ (by decide), l1.gpr, loadRA]
    · exact all.gpr r (by simp only [List.mem_cons, not_or] at hr ⊢; exact ⟨er, hr⟩)
  · rw [l2.mem, l1.mem]; exact (frame_FA svb fs).trans (frame_FA ob fr)
  · rw [l2.gpr, l1.mem, loadT2]
  · rw [l2.mem, l1.mem]; exact st

/-- `mulAt_ok` for powers of `z`. -/
theorem mulAtP {sv o x y : Nat} {qs : List Nat} {F : Nat → Fe} {z : Fe} {ea eb ee : Nat}
    (svb : sv + 56 ≤ ACC) (sva : sv % 8 = 0)
    (hq : Sep8 o qs = true) (ob : o + 56 ≤ ACC) (hx : x ∈ qs) (hy : y ∈ qs)
    (sep : o + 56 ≤ sv ∨ sv + 56 ≤ o) (hR : Sep8 sv qs = true) (noR : sv ∉ qs)
    (hFx : F x = VG.Proof.X448.pw z ea) (hFy : F y = VG.Proof.X448.pw z eb) (he : ea + eb = ee)
    {s : State} (h : CurE b s0 a qs F s) :
    WP isa (mulAt sv o x y) s (CurE b s0 a (o :: qs) (upd F o (VG.Proof.X448.pw z ee))) :=
  WP.mono (mulAt_ok svb sva hq ob hx hy sep hR noR h) fun _ ⟨c, h'⟩ =>
    ⟨c, h'.congr (fun _ hq => hq) fun _ _ => by rw [hFx, hFy, VG.Proof.X448.pw_mul, he]⟩

/-- In-place squares by the shared loop, saving in `sv`, for a power of `z`. -/
theorem squareLoopAtP {sv o n : Nat} {qs : List Nat} {F : Nat → Fe} {z : Fe} {ea : Nat}
    (svb : sv + 56 ≤ ACC) (sva : sv % 8 = 0)
    (hq : Sep8 o qs = true) (ob : o + 56 ≤ ACC) (hx : o ∈ qs)
    (hR : Sep8 sv qs = true) (noR : sv ∉ qs) (n1 : 1 ≤ n) (nmax : n < 2048)
    (hFx : F o = VG.Proof.X448.pw z ea) {s : State} (h : CurE b s0 a qs F s) :
    WP isa (squareLoopAt sv o n) s
      (CurE b s0 a (o :: qs) (upd F o (VG.Proof.X448.pw z (ea * 2 ^ n)))) :=
  WP.mono (squareLoopAt_ok svb sva hq ob hx hR noR n1 nmax h) fun _ ⟨c, h'⟩ =>
    ⟨c, h'.congr (fun _ hq => hq) fun _ _ => by rw [hFx, VG.Proof.X448.sqn_pw]⟩

private theorem sqn_one_add (y : Fe) (m : Nat) :
    VG.Proof.X448.sqn (VG.Proof.X448.sqn y 1) m = VG.Proof.X448.sqn y (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [VG.Proof.X448.sqn, ih]; rfl

private theorem squareRunP {sv o x n : Nat} {qs : List Nat} {F : Nat → Fe} {z : Fe} {ea : Nat}
    (n1 : 1 ≤ n) (nmax : n < 2048) (svb : sv + 56 ≤ ACC) (sva : sv % 8 = 0)
    (osep : (o + 56 ≤ sv ∨ sv + 56 ≤ o) ∧ Sep8 sv [o] = true)
    (hq : Sep8 o qs = true) (ob : o + 56 ≤ ACC) (hx : x ∈ qs)
    (hR : Sep8 sv qs = true) (noR : sv ∉ qs) (hFx : F x = VG.Proof.X448.pw z ea)
    {s : State} (h : CurE b s0 a qs F s) :
    WP isa (squareRunAt sv o x n) s
      (CurE b s0 a (o :: qs) (upd F o (VG.Proof.X448.pw z (ea * 2 ^ n)))) := by
  refine WP.mono (Q := CurE b s0 a (o :: qs) (upd F o (VG.Proof.X448.sqn (F x) n))) ?_ fun _ ⟨c, h'⟩ =>
    ⟨c, h'.congr (fun _ hq => hq) fun _ _ => by rw [hFx, VG.Proof.X448.sqn_pw]⟩
  unfold squareRunAt
  by_cases ox : o = x
  · subst x
    rw [ite_eq_left rfl]
    exact squareLoopAt_ok svb sva hq ob hx hR noR n1 nmax h
  rw [ite_eq_right ox]
  have first := mulAt_ok svb sva hq ob hx hx osep.1 hR noR h
  by_cases one : n = 1
  · subst one
    rw [ite_eq_left rfl]
    exact first
  rw [ite_eq_right one]
  have so : sv ≠ o := by rintro rfl; omega_using [osep.1]
  refine WP.seq (WP.mono first fun t after => ?_)
  refine WP.mono (squareLoopAt_ok svb sva (sep8_self hq ob) ob
    List.mem_cons_self (sep8_cons osep.2 hR) (by simp [so, noR]) (by omega_using [n1, one]) (by omega_using [nmax]) after)
    fun u ⟨c, result⟩ => ⟨c, result.congr (fun _ hq => List.mem_cons_of_mem _ hq) fun _ _ => ?_⟩
  rw [upd_upd, upd_self, ← show VG.Proof.X448.sqn (F x) 1 = F x * F x from rfl, sqn_one_add,
    show n - 1 + 1 = n by omega_using [n1]]

/-! ## The chain

Each slot of the chain holds a power `pw z e` of `z`, its exponent a closed
expression, so that each step reads its operands' exponents off the
previous slots (`look`) and the exponents are checked by `decide`. -/

/-- The elements after `chain223 Z2`: `z^(2²²³ - 1)` in `R` and
`z^(2²²² - 1)` in `T6`, for `z` in `Z2`. -/
def chainV (v : Nat → Fe) : Nat → Fe :=
  upd (upd v T6 (VG.Proof.X448.pw (v Z2) (2 ^ 222 - 1))) R (VG.Proof.X448.pw (v Z2) (2 ^ 223 - 1))

/-- A slot's element, read through the updates of literal slots. -/
macro "look" : tactic => `(tactic| simp (disch := decide) only [chainV, upd_self, upd_of_ne])

theorem notMemCons {q p : Nat} {qs : List Nat} (ne : q ≠ p) (rest : q ∉ qs) : q ∉ p :: qs := by
  simp [ne, rest]

/-- `T0`, where the inversion's tail saves its registers, is in none of the slots kept. -/
macro "noT0" : tactic =>
  `(tactic| repeat (first | with_reducible assumption | refine notMemCons (by decide) ?_))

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
  refine WP.seq (WP.mono (squareRunP (z := v Z2) (ea := 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by sep8) (by decide) hZ0 (by sep8) (by noSpill) (by look) h0) fun s1 h1 => ?_)
  refine WP.seq (WP.mono (mulAtP (z := v Z2) (ea := 1 * 2 ^ 1) (eb := 1) (ee := 2 ^ 2 - 1) (by decide) (by decide) (by sep8) (by decide) (by simp) (by simp [hZ0]) (by decide) (by sep8) (by noSpill)
    (by look) (by look) (by decide) h1) fun s2 h2 => ?_)
  refine WP.seq (WP.mono (squareRunP (z := v Z2) (ea := 2 ^ 2 - 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by sep8) (by decide) (by simp) (by sep8) (by noSpill) (by look) h2) fun s3 h3 => ?_)
  refine WP.seq (WP.mono (mulAtP (z := v Z2) (ea := (2 ^ 2 - 1) * 2 ^ 2) (eb := 2 ^ 2 - 1) (ee := 2 ^ 4 - 1) (by decide) (by decide) (by sep8) (by decide) (by simp) (by simp) (by decide) (by sep8) (by noSpill)
    (by look) (by look) (by decide) h3) fun s4 h4 => ?_)
  refine WP.seq (WP.mono (squareRunP (z := v Z2) (ea := 2 ^ 4 - 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by sep8) (by decide) (by simp) (by sep8) (by noSpill) (by look) h4) fun s5 h5 => ?_)
  refine WP.seq (WP.mono (mulAtP (z := v Z2) (ea := (2 ^ 4 - 1) * 2 ^ 4) (eb := 2 ^ 4 - 1) (ee := 2 ^ 8 - 1) (by decide) (by decide) (by sep8) (by decide) (by simp) (by simp) (by decide) (by sep8) (by noSpill)
    (by look) (by look) (by decide) h5) fun s6 h6 => ?_)
  refine WP.seq (WP.mono (squareRunP (z := v Z2) (ea := 2 ^ 8 - 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by sep8) (by decide) (by simp) (by sep8) (by noSpill) (by look) h6) fun s7 h7 => ?_)
  refine WP.seq (WP.mono (mulAtP (z := v Z2) (ea := (2 ^ 8 - 1) * 2 ^ 8) (eb := 2 ^ 8 - 1) (ee := 2 ^ 16 - 1) (by decide) (by decide) (by sep8) (by decide) (by simp) (by simp) (by decide) (by sep8) (by noSpill)
    (by look) (by look) (by decide) h7) fun s8 h8 => ?_)
  refine WP.seq (WP.mono (squareRunP (z := v Z2) (ea := 2 ^ 16 - 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by sep8) (by decide) (by simp) (by sep8) (by noSpill) (by look) h8) fun s9 h9 => ?_)
  refine WP.seq (WP.mono (mulAtP (z := v Z2) (ea := (2 ^ 16 - 1) * 2 ^ 16) (eb := 2 ^ 16 - 1) (ee := 2 ^ 32 - 1) (by decide) (by decide) (by sep8) (by decide) (by simp) (by simp) (by decide) (by sep8) (by noSpill)
    (by look) (by look) (by decide) h9) fun s10 h10 => ?_)
  refine WP.seq (WP.mono (squareRunP (z := v Z2) (ea := 2 ^ 32 - 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by sep8) (by decide) (by simp) (by sep8) (by noSpill) (by look) h10) fun s11 h11 => ?_)
  refine WP.seq (WP.mono (mulAtP (z := v Z2) (ea := (2 ^ 32 - 1) * 2 ^ 32) (eb := 2 ^ 32 - 1) (ee := 2 ^ 64 - 1) (by decide) (by decide) (by sep8) (by decide) (by simp) (by simp) (by decide) (by sep8) (by noSpill)
    (by look) (by look) (by decide) h11) fun s12 h12 => ?_)
  refine WP.seq (WP.mono (squareRunP (z := v Z2) (ea := 2 ^ 64 - 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by sep8) (by decide) (by simp) (by sep8) (by noSpill) (by look) h12) fun s13 h13 => ?_)
  refine WP.seq (WP.mono (mulAtP (z := v Z2) (ea := (2 ^ 64 - 1) * 2 ^ 64) (eb := 2 ^ 64 - 1) (ee := 2 ^ 128 - 1) (by decide) (by decide) (by sep8) (by decide) (by simp) (by simp) (by decide) (by sep8) (by noSpill)
    (by look) (by look) (by decide) h13) fun s14 h14 => ?_)
  refine WP.seq (WP.mono (squareRunP (z := v Z2) (ea := 2 ^ 128 - 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by sep8) (by decide) (by simp) (by sep8) (by noSpill) (by look) h14) fun s15 h15 => ?_)
  refine WP.seq (WP.mono (mulAtP (z := v Z2) (ea := (2 ^ 128 - 1) * 2 ^ 64) (eb := 2 ^ 64 - 1) (ee := 2 ^ 192 - 1) (by decide) (by decide) (by sep8) (by decide) (by simp) (by simp) (by decide) (by sep8) (by noSpill)
    (by look) (by look) (by decide) h15) fun s16 h16 => ?_)
  refine WP.seq (WP.mono (squareRunP (z := v Z2) (ea := 2 ^ 192 - 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by sep8) (by decide) (by simp) (by sep8) (by noSpill) (by look) h16) fun s17 h17 => ?_)
  refine WP.seq (WP.mono (mulAtP (z := v Z2) (ea := (2 ^ 192 - 1) * 2 ^ 16) (eb := 2 ^ 16 - 1) (ee := 2 ^ 208 - 1) (by decide) (by decide) (by sep8) (by decide) (by simp) (by simp) (by decide) (by sep8) (by noSpill)
    (by look) (by look) (by decide) h17) fun s18 h18 => ?_)
  refine WP.seq (WP.mono (squareRunP (z := v Z2) (ea := 2 ^ 208 - 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by sep8) (by decide) (by simp) (by sep8) (by noSpill) (by look) h18) fun s19 h19 => ?_)
  refine WP.seq (WP.mono (mulAtP (z := v Z2) (ea := (2 ^ 208 - 1) * 2 ^ 8) (eb := 2 ^ 8 - 1) (ee := 2 ^ 216 - 1) (by decide) (by decide) (by sep8) (by decide) (by simp) (by simp) (by decide) (by sep8) (by noSpill)
    (by look) (by look) (by decide) h19) fun s20 h20 => ?_)
  refine WP.seq (WP.mono (squareRunP (z := v Z2) (ea := 2 ^ 216 - 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by sep8) (by decide) (by simp) (by sep8) (by noSpill) (by look) h20) fun s21 h21 => ?_)
  refine WP.seq (WP.mono (mulAtP (z := v Z2) (ea := (2 ^ 216 - 1) * 2 ^ 4) (eb := 2 ^ 4 - 1) (ee := 2 ^ 220 - 1) (by decide) (by decide) (by sep8) (by decide) (by simp) (by simp) (by decide) (by sep8) (by noSpill)
    (by look) (by look) (by decide) h21) fun s22 h22 => ?_)
  refine WP.seq (WP.mono (squareRunP (z := v Z2) (ea := 2 ^ 220 - 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by sep8) (by decide) (by simp) (by sep8) (by noSpill) (by look) h22) fun s23 h23 => ?_)
  refine WP.seq (WP.mono (mulAtP (z := v Z2) (ea := (2 ^ 220 - 1) * 2 ^ 2) (eb := 2 ^ 2 - 1) (ee := 2 ^ 222 - 1) (by decide) (by decide) (by sep8) (by decide) (by simp) (by simp) (by decide) (by sep8) (by noSpill)
    (by look) (by look) (by decide) h23) fun s24 h24 => ?_)
  -- `T0` is not used again: the last two steps save there.
  obtain ⟨c24, h24⟩ := h24
  obtain h24 : CurE b s0 a (T6 :: Z2 :: qs) _ s24 := ⟨c24, h24.congr (fun q hq => by
    simp only [List.mem_cons] at hq ⊢; rcases hq with rfl | rfl | hq <;> simp [*]) fun _ _ => rfl⟩
  refine WP.seq (WP.mono (squareRunP (z := v Z2) (ea := 2 ^ 222 - 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by sep8) (by decide) (by simp) (by sep8) (by noT0) (by look) h24) fun s25 h25 => ?_)
  refine WP.mono (mulAtP (z := v Z2) (ea := (2 ^ 222 - 1) * 2 ^ 1) (eb := 1) (ee := 2 ^ 223 - 1) (by decide) (by decide)
    (by sep8) (by decide) (by simp) (by simp) (by decide) (by sep8) (by noT0)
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
    (by sep8) (by decide) (by simp) (by sep8) (by noT0) (by decide) (by decide) (by look) h1)
    fun s2 h2 => ?_)
  refine WP.seq (WP.mono (squareLoopAtP (z := v Z2) (ea := 2 ^ 222 - 1) (by decide) (by decide)
    (by sep8) (by decide) (by simp) (by sep8) (by noT0) (by decide) (by decide) (by look) h2)
    fun s3 h3 => ?_)
  refine WP.seq (WP.mono (mulAtP (z := v Z2) (ea := (2 ^ 222 - 1) * 2 ^ 2) (eb := 1)
    (ee := (2 ^ 222 - 1) * 2 ^ 2 + 1) (by decide) (by decide) (by sep8) (by decide) (by simp)
    (by repeat (first | exact hZf | apply List.mem_cons_of_mem)) (by decide) (by sep8) (by noT0)
    (by look) (by look; exact (VG.Proof.X448.pw_one _).symm) rfl h3) fun s4 h4 => ?_)
  refine WP.mono (mulAtP (z := v Z2) (ea := (2 ^ 223 - 1) * 2 ^ 225)
    (eb := (2 ^ 222 - 1) * 2 ^ 2 + 1) (ee := P - 2) (by decide) (by decide) (by sep8)
    (by decide) (by simp) (by simp) (by decide) (by sep8) (by noT0)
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
