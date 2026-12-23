module

public import VerifiedGarbage.Impl.MlDsa.RISCV64.CacheCopy
public import VerifiedGarbage.Proof.MlDsa.RISCV64.KeyGen.Base
public import VerifiedGarbage.Proof.MlDsa.RISCV64.KeyGen.Piece
public import VerifiedGarbage.Proof.MlDsa.RISCV64.KeyGen.Site
public import VerifiedGarbage.Proof.MlDsa.Pack.Written
import VerifiedGarbage.Proof.MlDsa.RowsContract
import VerifiedGarbage.Proof.MlDsa.PreparedKey.Values
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.RISCV64.Loops
import VerifiedGarbage.Proof.MlKem.RISCV64.Common
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RISCV64.RegUpd
import VerifiedGarbage.Proof.Framework.RISCV64.Steps
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.Impl.MlDsa.RISCV64.CacheCopy
meta import VerifiedGarbage.Proof.MlDsa.RISCV64.KeyGen.Base
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint

public import VerifiedGarbage.TCB.RISCV64.Target
/-!
# ML-DSA on RISC-V: polynomials copied from a key's rows

`cacheCopy off dst len` (`Impl/MlDsa/RISCV64/CacheCopy.lean`) moves
`s3 + off`, the pointer `dst` and `len` into `a0`–`a2` (`block_ok`), then
copies the `len` bytes (ML-KEM's `copy_loop`): what it keeps and writes
(`cacheCopy_ok`). Two runs whose stack pointers, `s3` and `dst`'s register
agree leak the same (`cacheCopy_tr`): the moves access no memory, and the
loop's addresses are `a0`, `a1` and its count `a2`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.RISCV64.CacheCopy

open VG VG.RISCV64 VG.RISCV64.RegUpd
open VG.Impl.MlDsa.RISCV64.KeyGen (Ptr Arg glue)
open VG.Impl.MlDsa.RISCV64.CacheCopy
open VG.Proof.MlDsa.RISCV64.KeyGen (glueOk glueSt argVal loadImm_ok glue_ok)
open VG.Spec.Sha3 (bytesAt)

/-- The moves after `a0`'s. -/
abbrev cArgs (dst : Ptr) (len : Nat) : List (Reg × Arg) := [(.a1, .ptr dst), (.a2, .imm len)]

/-- The copy's loop, from its pointers and count. -/
theorem loop_tr : RelCT isa (fun (x y : State) => x.sp = y.sp ∧ ∀ r ∈ [Reg.a0, .a1, .a2], x.gpr r = y.gpr r)
    (.loop (.block Impl.MlKem.RISCV64.copyBody) (.nonzero .a2)) fun _ _ => True :=
  RelCT.taint (A := VG.RISCV64.taint) (Taint.ofRegs [.a0, .a1, .a2])
    (fun x y h => ⟨h.1, fun r hr => h.2 r (Taint.mem_ofRegs.mp hr)⟩) (by taint_decide)

section
variable {off len : Nat} {dst : Ptr} (ho : off < 2 ^ 31 - 2048) (hg : glueOk (cArgs dst len) = true)
include ho hg

theorem block_ok (s : State) :
    WP isa (.block (Arg.instrs .a0 (.ptr (.s3, off)) ++ glue (cArgs dst len))) s fun u =>
      u.gpr .a0 = s.gpr .s3 + BitVec.ofNat 64 off ∧ u.gpr .a1 = s.gpr dst.1 + BitVec.ofNat 64 dst.2 ∧
      u.gpr .a2 = BitVec.ofNat 64 len ∧ (∀ r ∈ preserved, u.gpr r = s.gpr r) ∧ u.mem = s.mem ∧
      u.rd = s.rd ∧ u.wr = s.wr ∧ u.sp = s.sp := by
  have hd : dst.1 ≠ .a0 := by
    simp only [glueOk, List.all_cons, Bool.and_eq_true, KeyGen.argOk, Bool.or_eq_true, beq_iff_eq] at hg
    rcases hg.1.2.1 with ((h | h) | h) | h <;> rw [h] <;> decide
  rw [WP.block_append_iff, Arg.instrs, WP.block_append_iff]
  refine WP.mono (loadImm_ok .a0 ho s) fun s₁ e₁ => ?_
  subst e₁
  refine Steps.WP.cons exec_add (WP.block_nil ?_)
  refine WP.mono (glue_ok hg _) fun u e => ?_
  subst e
  simp only [glueSt, argVal]
  refine ⟨?_, ?_, ?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  · rw [gpr_write_of_ne _ _ (by decide), gpr_write_of_ne _ _ (by decide), gpr_write_self,
      gpr_write_of_ne _ _ (by decide), gpr_write_self, BitVec.add_comm]
  · rw [gpr_write_of_ne _ _ (by decide), gpr_write_self, gpr_write_of_ne _ _ hd, gpr_write_of_ne _ _ hd]
  · rw [gpr_write_self]
  · obtain ⟨-, n1, n2, n3, -, -⟩ := Proof.MlKem.RISCV64.pres_ne hr
    rw [gpr_write_of_ne _ _ n3, gpr_write_of_ne _ _ n2, gpr_write_of_ne _ _ n1, gpr_write_of_ne _ _ n1]

/-- The copy: the `len` bytes at `s3 + off` at `dst`, which only they change. -/
theorem cacheCopy_ok (hl : len < 2 ^ 64) (hl0 : 0 < len) {s : State}
    (hd : Region.Disjoint ⟨s.gpr .s3 + BitVec.ofNat 64 off, len⟩ ⟨s.gpr dst.1 + BitVec.ofNat 64 dst.2, len⟩)
    (cr : Covers [⟨s.gpr .s3 + BitVec.ofNat 64 off, len⟩] (s.rd ++ s.wr))
    (cw : Covers [⟨s.gpr dst.1 + BitVec.ofNat 64 dst.2, len⟩] s.wr) :
    WP isa (cacheCopy off dst len) s fun s' =>
      (∀ r ∈ preserved, s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      Frame [⟨s.gpr dst.1 + BitVec.ofNat 64 dst.2, len⟩] s.mem s'.mem ∧
      bytesAt s'.mem (s.gpr dst.1 + BitVec.ofNat 64 dst.2) len =
        bytesAt s.mem (s.gpr .s3 + BitVec.ofNat 64 off) len := by
  unfold cacheCopy
  refine WP.seq (WP.mono (block_ok ho hg s) fun u ⟨g0, g1, g2, cs, m, rd, wr, sp⟩ => ?_)
  refine WP.mono (Proof.MlKem.RISCV64.copy_loop hl hl0 hd (by rw [rd, wr]; exact cr) (by rw [wr]; exact cw) g0 g1 g2)
    fun s' ⟨cs', rd', wr', sp', fr, hb⟩ => ⟨fun r hr => (cs' r hr).trans (cs r hr), rd'.trans rd, wr'.trans wr,
      sp'.trans sp, by rw [← m]; exact fr, by rw [hb, m]⟩

/-- Two runs that agree on the stack pointer, `s3` and `dst`'s register leak the same. -/
theorem cacheCopy_tr {P : State → State → Prop}
    (hP : ∀ x y, P x y → x.sp = y.sp ∧ x.gpr .s3 = y.gpr .s3 ∧ x.gpr dst.1 = y.gpr dst.1) :
    RelCT isa P (cacheCopy off dst len) fun _ _ => True := by
  unfold cacheCopy
  have hm : (Arg.instrs .a0 (.ptr (.s3, off)) ++ glue (cArgs dst len)).all Pack.noMem = true := by
    rw [List.all_append, KeyGen.glue_noMem, Bool.and_true]; rfl
  refine RelCT.seq (R := fun (x y : State) => x.sp = y.sp ∧ ∀ r ∈ [Reg.a0, .a1, .a2], x.gpr r = y.gpr r) ?_
    loop_tr
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨ht, -⟩ := Pack.relct_noMem (P := P) hm s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨_, u₁, f₁, g₁⟩ := block_ok ho hg s₁
  obtain ⟨_, u₂, f₂, g₂⟩ := block_ok ho hg s₂
  obtain ⟨-, rfl⟩ := Exec.det e₁ f₁
  obtain ⟨-, rfl⟩ := Exec.det e₂ f₂
  obtain ⟨hsp, h3, hb⟩ := hP _ _ hp
  refine ⟨ht, by rw [g₁.2.2.2.2.2.2.2, g₂.2.2.2.2.2.2.2, hsp], fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rw [g₁.1, g₂.1, h3]
  · rw [g₁.2.1, g₂.2.1, hb]
  · rw [g₁.2.2.1, g₂.2.2.1]

end

/-! ## Copies from a key's rows to the working space -/

/-- The copy's arguments, to `scratch + o`. -/
theorem rowGlue {o len : Nat} (h : o + len < 2 ^ 31 - 2048) : glueOk (cArgs (.s11, o) len) = true := by
  simp only [glueOk, cArgs, KeyGen.argReg, KeyGen.argOk, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨by decide, by decide, by omega_using [h]⟩, ⟨by decide, by omega_using [h]⟩, trivial⟩

/-- `len` bytes at `off` of the `N` bytes at `c`, in `s3`, which are only read, to `scratch + o`. -/
theorem rowCopy_ok {L : Proof.MlKem.RISCV64.Lay} {Wb : List Nat} {STK : Nat} {s : State} (hs : KeyGen.Site L Wb STK s)
    {c : Addr} {N off o len : Nat} (h3 : s.gpr .s3 = c) (hr : (⟨c, N⟩ : Region) ∈ s.rd) (hd : (L.buf 0).Disjoint ⟨c, N⟩)
    (ho : off + len ≤ N) (ho31 : off < 2 ^ 31 - 2048) (hb : o + len ≤ L.size 0)
    (hb31 : o + len < 2 ^ 31 - 2048) (h0 : 0 < len) :
    WP isa (cacheCopy off (.s11, o) len) s fun s' =>
      Proof.MlKem.RISCV64.Kept (L.RL [(0, o, len)]) s s' ∧
      bytesAt s'.mem (L.A 0 o) len = bytesAt s.mem (c + BitVec.ofNat 64 off) len := by
  have hS : s.gpr .s3 + BitVec.ofNat 64 off = c + BitVec.ofNat 64 off := by rw [h3]
  have hD : s.gpr .s11 + BitVec.ofNat 64 o = L.A 0 o := by rw [hs.s11]
  have csub : Region.Sub ⟨c + BitVec.ofNat 64 off, len⟩ ⟨c, N⟩ := Offset.sub_base _ ho
  refine WP.mono (cacheCopy_ok (off := off) (dst := (.s11, o)) (len := len) (s := s) ho31 (rowGlue hb31)
    (by omega_using [hb31]) h0
    (by show Region.Disjoint ⟨s.gpr .s3 + _, len⟩ ⟨s.gpr .s11 + BitVec.ofNat 64 o, len⟩
        rw [hS, hD]; exact ((hd.sub_left (Proof.MlKem.RISCV64.Lay.R_sub (L := L) (i := 0) hb)).sub_right csub).symm)
    (Covers.of_sub fun r hr' => by
      rw [List.mem_singleton] at hr'; subst hr'
      exact ⟨⟨c, N⟩, List.mem_append_left _ hr, off, by rw [hS], ho⟩)
    (by show Covers [⟨s.gpr .s11 + BitVec.ofNat 64 o, len⟩] s.wr
        rw [hD]; exact Proof.MlKem.RISCV64.Lay.covers (hs.cw 0 hs.w0 (by decide)) hb))
    fun s' ⟨cs, rd', wr', sp', fr, hb'⟩ => ?_
  change Frame [⟨s.gpr .s11 + BitVec.ofNat 64 o, len⟩] _ _ at fr
  change bytesAt s'.mem (s.gpr .s11 + BitVec.ofNat 64 o) len = _ at hb'
  rw [hD] at fr hb'
  rw [hS] at hb'
  exact ⟨⟨cs, sp', rd', wr', fr⟩, hb'⟩

/-- Two runs that agree on the stack pointer, `s3` and `scratch` leak the same. -/
theorem rowCopy_tr {off o len : Nat} (ho31 : off < 2 ^ 31 - 2048) (hb31 : o + len < 2 ^ 31 - 2048)
    {P : State → State → Prop}
    (hP : ∀ x y, P x y → x.sp = y.sp ∧ x.gpr .s3 = y.gpr .s3 ∧ x.gpr .s11 = y.gpr .s11) :
    RelCT isa P (cacheCopy off (.s11, o) len) fun _ _ => True :=
  cacheCopy_tr ho31 (rowGlue hb31) hP

/-! ## Copies between pointers of the layout -/

section
variable {src dst : Ptr} {len : Nat} (hg : glueOk [(.a0, .ptr src), (.a1, .ptr dst), (.a2, .imm len)] = true)
include hg

theorem copyN_ok (hl0 : 0 < len) {s : State}
    (hd : Region.Disjoint ⟨s.gpr src.1 + BitVec.ofNat 64 src.2, len⟩ ⟨s.gpr dst.1 + BitVec.ofNat 64 dst.2, len⟩)
    (cr : Covers [⟨s.gpr src.1 + BitVec.ofNat 64 src.2, len⟩] (s.rd ++ s.wr))
    (cw : Covers [⟨s.gpr dst.1 + BitVec.ofNat 64 dst.2, len⟩] s.wr) :
    WP isa (copyN src dst len) s fun s' =>
      (∀ r ∈ preserved, s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      Frame [⟨s.gpr dst.1 + BitVec.ofNat 64 dst.2, len⟩] s.mem s'.mem ∧
      bytesAt s'.mem (s.gpr dst.1 + BitVec.ofNat 64 dst.2) len =
        bytesAt s.mem (s.gpr src.1 + BitVec.ofNat 64 src.2) len := by
  have hlen : len < 2 ^ 31 - 2048 := by
    simp only [glueOk, List.all_cons, List.all_nil, Bool.and_eq_true, KeyGen.argOk, decide_eq_true_eq] at hg
    exact hg.2.2.1.2
  unfold copyN
  refine WP.seq (WP.mono (glue_ok hg s) fun u e => ?_)
  subst e
  have g0 : (glueSt s [(.a0, .ptr src), (.a1, .ptr dst), (.a2, .imm len)]).gpr .a0 =
      s.gpr src.1 + BitVec.ofNat 64 src.2 :=
    KeyGen.glueSt_arg (d := .a0) (a := .ptr src) s hg (by simp) (by simp)
  have g1 : (glueSt s [(.a0, .ptr src), (.a1, .ptr dst), (.a2, .imm len)]).gpr .a1 =
      s.gpr dst.1 + BitVec.ofNat 64 dst.2 :=
    KeyGen.glueSt_arg (d := .a1) (a := .ptr dst) s hg (by simp) (by simp)
  have g2 : (glueSt s [(.a0, .ptr src), (.a1, .ptr dst), (.a2, .imm len)]).gpr .a2 = BitVec.ofNat 64 len :=
    KeyGen.glueSt_arg (d := .a2) (a := .imm len) s hg (by simp) (by simp)
  refine WP.mono (Proof.MlKem.RISCV64.copy_loop (by omega_using [hlen]) hl0 hd
    (by rw [KeyGen.glueSt_rd, KeyGen.glueSt_wr]; exact cr) (by rw [KeyGen.glueSt_wr]; exact cw) g0 g1 g2)
    fun s' ⟨cs, rd, wr, sp, fr, hb⟩ => ⟨fun r hr => (cs r hr).trans (KeyGen.glueSt_pres s hg r hr),
      rd.trans (KeyGen.glueSt_rd _ _), wr.trans (KeyGen.glueSt_wr _ _), sp.trans (KeyGen.glueSt_sp _ _),
      by rw [← KeyGen.glueSt_mem s [(.a0, .ptr src), (.a1, .ptr dst), (.a2, .imm len)]]; exact fr,
      by rw [hb, KeyGen.glueSt_mem]⟩

/-- Two runs that agree on the stack pointer and the pointers' registers leak the same. -/
theorem copyN_tr {P : State → State → Prop}
    (hP : ∀ x y, P x y → x.sp = y.sp ∧ x.gpr src.1 = y.gpr src.1 ∧ x.gpr dst.1 = y.gpr dst.1) :
    RelCT isa P (copyN src dst len) fun _ _ => True := by
  unfold copyN
  refine RelCT.seq (R := fun (x y : State) => x.sp = y.sp ∧ ∀ r ∈ [Reg.a0, .a1, .a2], x.gpr r = y.gpr r) ?_
    loop_tr
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨ht, -⟩ := Pack.relct_noMem (P := P) (KeyGen.glue_noMem _) s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨_, u₁, f₁, g₁⟩ := glue_ok hg s₁
  obtain ⟨_, u₂, f₂, g₂⟩ := glue_ok hg s₂
  obtain ⟨-, rfl⟩ := Exec.det e₁ f₁
  obtain ⟨-, rfl⟩ := Exec.det e₂ f₂
  subst g₁ g₂
  obtain ⟨hsp, hs, hd⟩ := hP _ _ hp
  refine ⟨ht, by rw [KeyGen.glueSt_sp, KeyGen.glueSt_sp, hsp], fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rw [KeyGen.glueSt_arg (d := .a0) (a := .ptr src) _ hg (by simp) (by simp),
      KeyGen.glueSt_arg (d := .a0) (a := .ptr src) _ hg (by simp) (by simp)]
    simp only [argVal, hs]
  · rw [KeyGen.glueSt_arg (d := .a1) (a := .ptr dst) _ hg (by simp) (by simp),
      KeyGen.glueSt_arg (d := .a1) (a := .ptr dst) _ hg (by simp) (by simp)]
    simp only [argVal, hd]
  · rw [KeyGen.glueSt_arg (d := .a2) (a := .imm len) _ hg (by simp) (by simp),
      KeyGen.glueSt_arg (d := .a2) (a := .imm len) _ hg (by simp) (by simp)]
    rfl

end

/-- The selection of the cache pointer `a` by its length `b`, without a branch. -/
theorem sel_eq (a b : BitVec 64) :
    (a &&& (0#64 - if 0#64 < b then 1#64 else 0#64)) = if b = 0 then 0 else a := by
  by_cases h : b = 0
  · subst h; simp
  · have : (0#64 : BitVec 64) < b := by
      rw [BitVec.lt_def]; have := (BitVec.toNat_ne_iff_ne).mpr h; simp at this ⊢; omega_using [this]
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_left_of_eq_true _ _ (eq_true this), show (0#64 : BitVec 64) - 1#64 = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]

/-- A branch on `s3`, which the runs agree on, of the pieces of a function. -/
theorem pieceIte {Pre : State → Prop} {Pub : State → State → Prop} {I J : State → State → Prop}
    (hI : ∀ σ₁ σ₂ x y, Pre σ₁ → Pre σ₂ → Pub σ₁ σ₂ → I σ₁ x → I σ₂ y → x.gpr .s3 = y.gpr .s3) {c₁ c₂ : Prog isa}
    (h₁ : KeyGen.Piece Pre Pub (fun σ s => I σ s ∧ s.gpr .s3 ≠ 0) J c₁)
    (h₂ : KeyGen.Piece Pre Pub (fun σ s => I σ s ∧ s.gpr .s3 = 0) J c₂) :
    KeyGen.Piece Pre Pub I J (.ite (.nonzero .s3) c₁ c₂) := by
  refine ⟨fun σ s hp h => WP.ite _ (Steps.eval_nonzero s .s3) (fun hb => h₁.ok σ s hp ⟨h, by simpa using hb⟩)
    fun hb => h₂.ok σ s hp ⟨h, by simpa using hb⟩, ?_⟩
  have e3 : ∀ x y, KeyGen.Rel2 Pre Pub I x y → x.gpr .s3 = y.gpr .s3 :=
    fun x y ⟨σ₁, σ₂, p₁, p₂, pub, i₁, i₂⟩ => hI σ₁ σ₂ x y p₁ p₂ pub i₁ i₂
  refine RelCT.ite (fun x y h => by rw [Steps.eval_nonzero, Steps.eval_nonzero, e3 x y h]) ?_ ?_
  · refine RelCT.mono h₁.tr (fun x y ⟨⟨σ₁, σ₂, p₁, p₂, pub, i₁, i₂⟩, hb⟩ => ?_) fun _ _ h => h
    have ex := e3 x y ⟨σ₁, σ₂, p₁, p₂, pub, i₁, i₂⟩
    rw [Steps.eval_nonzero] at hb
    have hx : x.gpr .s3 ≠ 0 := by simpa using hb
    exact ⟨σ₁, σ₂, p₁, p₂, pub, ⟨i₁, hx⟩, i₂, by rw [← ex]; exact hx⟩
  · refine RelCT.mono h₂.tr (fun x y ⟨⟨σ₁, σ₂, p₁, p₂, pub, i₁, i₂⟩, hb⟩ => ?_) fun _ _ h => h
    have ex := e3 x y ⟨σ₁, σ₂, p₁, p₂, pub, i₁, i₂⟩
    rw [Steps.eval_nonzero] at hb
    have hx : x.gpr .s3 = 0 := by simpa using hb
    exact ⟨σ₁, σ₂, p₁, p₂, pub, ⟨i₁, hx⟩, i₂, by rw [← ex]; exact hx⟩

/-! ## Doubleword copies -/

section
variable {s : State} {x y c : BitVec 64}

theorem copyDBody_ok (h3 : s.gpr .a0 = x) (h4 : s.gpr .a1 = y) (h5 : s.gpr .a2 = c)
    (ax : x.toNat % 8 = 0) (ay : y.toNat % 8 = 0)
    (ir : InRegions (s.rd ++ s.wr) x 8) (ow : InRegions s.wr y 8) :
    WP isa (.block copyDBody) s fun s' =>
      s'.gpr .a0 = x + BitVec.ofNat 64 8 ∧ s'.gpr .a1 = y + BitVec.ofNat 64 8 ∧
      s'.gpr .a2 = c - BitVec.ofNat 64 1 ∧ s'.mem = s.mem.writeW y (s.mem.readW x 64) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ ∀ r ∈ preserved, s'.gpr r = s.gpr r := by
  refine Steps.wp_ld (a := x) (by decide) (by rw [h3]; simp) ax ir fun s₁ h₁ =>
    Steps.wp_sd (a := y) (by decide) (by rw [h₁.other _ (by decide), h4]; simp) ay (by rw [h₁.wr]; exact ow)
      fun s₂ h₂ => Steps.wp_addi (by decide) fun s₃ h₃ => Steps.wp_addi (by decide) fun s₄ h₄ =>
      Steps.wp_subi (by decide) fun s₅ h₅ => WP.block_nil ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_⟩
  · rw [h₅.other _ (by decide), h₄.other _ (by decide), h₃.gpr, h₂.gpr, h₁.other _ (by decide), h3]
  · rw [h₅.other _ (by decide), h₄.gpr, h₃.other _ (by decide), h₂.gpr, h₁.other _ (by decide), h4]
  · rw [h₅.gpr, h₄.other _ (by decide), h₃.other _ (by decide), h₂.gpr, h₁.other _ (by decide), h5]
  · rw [h₅.mem, h₄.mem, h₃.mem, h₂.mem, h₁.gpr, h₁.mem]
  · rw [h₅.rd, h₄.rd, h₃.rd, h₂.rd, h₁.rd]
  · rw [h₅.wr, h₄.wr, h₃.wr, h₂.wr, h₁.wr]
  · rw [h₅.sp, h₄.sp, h₃.sp, h₂.sp, h₁.sp]
  · obtain ⟨n0, n1, n2, n3, n4, n5⟩ := Proof.MlKem.RISCV64.pres_ne hr
    rw [h₅.other _ n3, h₄.other _ n2, h₃.other _ n1, h₂.gpr, h₁.other _ n4]

end

/-- A doubleword written is its eight bytes written. -/
theorem written_dword (m : Mem) (out : Addr) (v : BitVec 64) :
    Pack.Written m (m.writeW out v) out 8 (fun j => v.extractLsb' (8 * j) 8) := by
  intro x
  simp only [Mem.writeW, show 64 / 8 = 8 by rfl, Mem.write]
  rfl

theorem align8_add {p : BitVec 64} (hp : p.toNat % 8 = 0) (k : Nat) :
    (p + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using [hp]

/-- After copying `k` of `n` doublewords from `S` to `D`. -/
structure CopyDInv (S D : Addr) (n : Nat) (s₀ : State) (k : Nat) (s : State) : Prop where
  a0 : s.gpr .a0 = S + BitVec.ofNat 64 (8 * k)
  a1 : s.gpr .a1 = D + BitVec.ofNat 64 (8 * k)
  a2 : s.gpr .a2 = BitVec.ofNat 64 (n - k)
  cs : ∀ r ∈ preserved, s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  frame : Frame [⟨D, 8 * n⟩] s₀.mem s.mem
  bytes : ∀ t < 8 * k, s.mem (D + BitVec.ofNat 64 t) = s₀.mem (S + BitVec.ofNat 64 t)

theorem copyD_step {S D : Addr} {n : Nat} {s₀ : State} (hn : 8 * n < 2 ^ 64)
    (aS : S.toNat % 8 = 0) (aD : D.toNat % 8 = 0)
    (hd : (⟨S, 8 * n⟩ : Region).Disjoint ⟨D, 8 * n⟩)
    (cr : Covers [⟨S, 8 * n⟩] (s₀.rd ++ s₀.wr)) (cw : Covers [⟨D, 8 * n⟩] s₀.wr)
    {k : Nat} (hk : k < n) {s : State} (h : CopyDInv S D n s₀ k s) :
    WP isa (.block copyDBody) s fun s' =>
      CopyDInv S D n s₀ (k + 1) s' ∧ (s'.gpr .a2 != 0) = decide (k + 1 ≠ n) := by
  have cS : (⟨S, 8 * n⟩ : Region).Contains (S + BitVec.ofNat 64 (8 * k)) 8 :=
    Offset.contains_base _ (by omega_using [hk]) (by omega_using [hn, hk])
  have cD : (⟨D, 8 * n⟩ : Region).Contains (D + BitVec.ofNat 64 (8 * k)) 8 :=
    Offset.contains_base _ (by omega_using [hk]) (by omega_using [hn, hk])
  refine WP.mono (copyDBody_ok h.a0 h.a1 h.a2 (align8_add aS k) (align8_add aD k)
    (by rw [h.rd, h.wr]; exact cr _ _ ⟨_, List.mem_singleton_self _, cS⟩)
    (by rw [h.wr]; exact cw _ _ ⟨_, List.mem_singleton_self _, cD⟩))
    fun s' ⟨r3, r4, r5, m, rd, wr, sp, cs⟩ => ?_
  have hw : Pack.Written s.mem s'.mem (D + BitVec.ofNat 64 (8 * k)) 8
      (fun j => s₀.mem (S + BitVec.ofNat 64 (8 * k + j))) := by
    rw [m]
    refine (written_dword s.mem _ (s.mem.readW (S + BitVec.ofNat 64 (8 * k)) 64)).congr fun j hj => ?_
    simp only [Mem.readW, BitVec.setWidth_eq]
    rw [Mem.extractLsb'_read _ _ hj, Proof.MlKem.RISCV64.ptr_add]
    exact h.frame _ fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact hd _ (Offset.contains_base S (show 8 * k + j + 1 ≤ 8 * n by omega_using [hk, hj])
        (by omega_using [hn, hk, hj]))
  obtain ⟨hf', hb'⟩ := Pack.Written.step h.frame h.bytes hw (by omega_using [hk]) hn
  refine ⟨⟨?_, ?_, ?_, fun r hr => (cs r hr).trans (h.cs r hr), rd.trans h.rd, wr.trans h.wr,
    sp.trans h.sp, hf', fun t ht => hb' t (by omega_using [ht])⟩, ?_⟩
  · rw [r3]; exact Proof.MlKem.RISCV64.ptr_succ S 8 k
  · rw [r4]; exact Proof.MlKem.RISCV64.ptr_succ D 8 k
  · rw [r5]; exact Proof.MlKem.RISCV64.count_sub hk
  · rw [r5, Proof.MlKem.RISCV64.count_sub hk]; exact Proof.MlKem.RISCV64.count_nz hk (by omega_using [hn])

/-- `n` doublewords copied from `S` to `D`, with the pointers and the count
set up in `a0`–`a2`. -/
theorem copyD_loop {S D : Addr} {n : Nat} {s₀ : State} (hn : 8 * n < 2 ^ 64) (hn0 : 0 < n)
    (aS : S.toNat % 8 = 0) (aD : D.toNat % 8 = 0)
    (hd : (⟨S, 8 * n⟩ : Region).Disjoint ⟨D, 8 * n⟩)
    (cr : Covers [⟨S, 8 * n⟩] (s₀.rd ++ s₀.wr)) (cw : Covers [⟨D, 8 * n⟩] s₀.wr)
    (h3 : s₀.gpr .a0 = S) (h4 : s₀.gpr .a1 = D) (h5 : s₀.gpr .a2 = BitVec.ofNat 64 n) :
    WP isa (.loop (.block copyDBody) (.nonzero .a2)) s₀ fun s =>
      (∀ r ∈ preserved, s.gpr r = s₀.gpr r) ∧ s.rd = s₀.rd ∧ s.wr = s₀.wr ∧ s.sp = s₀.sp ∧
      Frame [⟨D, 8 * n⟩] s₀.mem s.mem ∧ bytesAt s.mem D (8 * n) = bytesAt s₀.mem S (8 * n) :=
  Proof.MlKem.RISCV64.wp_loop_nz (CopyDInv S D n s₀) hn0 (fun k hk s h => copyD_step hn aS aD hd cr cw hk h)
    (fun s h => ⟨h.cs, h.rd, h.wr, h.sp, h.frame, by
      simp only [bytesAt]
      exact List.map_congr_left fun i hi => h.bytes i (List.mem_range.mp hi)⟩)
    ⟨by rw [h3]; simp, by rw [h4]; simp, by rw [h5]; simp, fun _ _ => rfl, rfl, rfl, rfl, Frame.refl _ _,
      fun t ht => absurd ht (by omega_using [ht])⟩

end VG.Proof.MlDsa.RISCV64.CacheCopy
