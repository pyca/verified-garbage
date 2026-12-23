module

public import VerifiedGarbage.Proof.Framework.X86_64.KeepReg
public import VerifiedGarbage.Impl.Ed448.X86_64.Point64
public import VerifiedGarbage.Proof.Ed448.Formulas
public import VerifiedGarbage.Proof.X448.X86_64.Env
public import VerifiedGarbage.Proof.X448.X86_64.Call
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.VecKeep
import VerifiedGarbage.Proof.X448.X86_64.AddSub
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.PlainSimp
public import VerifiedGarbage.Spec.Ed448
public import VerifiedGarbage.Spec.X448
public import VerifiedGarbage.TCB.Artifact

/-!
# Ed448's point functions on x86-64: what they compute

Untrusted: everything here is checked by Lean. A function running the field
program `ops` (`fn ops`) changes the slots as `evalOps ops` (`fieldCode_ok`)
and nothing else but the registers `clob` (`fnWith_ok`): `saves` changes only
`xmm1`–`xmm4` (`saves_ok`), and `restores` only registers of `clob`
(`restores_ok`). Its bytes change only in the slots its operations write and
in the product's words (`fieldCode_frame`). The doubling's
values are RFC 8032's (`doubleOps_eval`), the affine addition's `addOps`'s
for a second point with `Z = 1` (`addAffineOps_eval`).
-/

@[expose] public section

namespace VG.Proof.Ed448.X86_64.Point64

open VG VG.X86_64 VG.Impl.Ed448 VG.Impl.Ed448.X86_64 VG.Impl.Ed448.X86_64.Point64 VG.Proof.Ed448
open VG.Proof.X448.X86_64 (Scr Index Env E Keep FieldOk clob wclob wclob_sub keepIn_ok keepOut_ok ofs Outside
  Outside2 E_update slot_lt)
open VG.Impl.X448.X86_64 (slot ACC keepIn keepOut)

private theorem setXmm_gpr (s : State) (r : XReg) (v : BitVec 128) : (s.setXmm r v).gpr = s.gpr := rfl
private theorem setXmm_mem (s : State) (r : XReg) (v : BitVec 128) : (s.setXmm r v).mem = s.mem := rfl
private theorem setXmm_rd (s : State) (r : XReg) (v : BitVec 128) : (s.setXmm r v).rd = s.rd := rfl
private theorem setXmm_wr (s : State) (r : XReg) (v : BitVec 128) : (s.setXmm r v).wr = s.wr := rfl

/-- The registers the point functions may change: `clob` but `rbx`, which they keep in `xmm6`. -/
def pclob : List Reg := [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

theorem pclob_sub : pclob ⊆ clob := fun r h => (show ∀ r ∈ pclob, r ∈ clob by decide) r h

/-- The registers the functions restore. -/
abbrev keptRegs : List Reg := kept.map Prod.fst

theorem saves_ok (s : State) :
    WP isa (.block saves) s fun t => t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  apply WP.of_runBlock
  simp only [saves, kept, List.map_cons, List.map_nil, runBlock_cons, runStep_some, runBlock_nil, exec,
    XOp.exec, Option.some.injEq, exists_eq_left', setXmm_gpr, setXmm_mem, setXmm_rd, setXmm_wr]
  exact ⟨trivial, trivial, trivial, trivial⟩

theorem restores_ok (s : State) :
    WP isa (.block restores) s fun t => (∀ r, r ∉ keptRegs → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧
      t.rd = s.rd ∧ t.wr = s.wr := by
  apply WP.of_runBlock
  simp only [restores, kept, List.map_cons, List.map_nil, runBlock_cons, runStep_some, runBlock_nil, exec,
    Option.some.injEq, exists_eq_left']
  refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [keptRegs, kept, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hr
  simp only [RegUpd.gpr_setReg_of_ne _ _ hr.1, RegUpd.gpr_setReg_of_ne _ _ hr.2.1,
    RegUpd.gpr_setReg_of_ne _ _ hr.2.2.1, RegUpd.gpr_setReg_of_ne _ _ hr.2.2.2]

/-! ## The bytes a field program writes -/

/-- The byte at `x` is outside the slot that `op` writes. -/
def OutOf (base : Addr) (x : Addr) (op : FOp) : Prop :=
  ofs base x < slot (fopDest op) ∨ slot (fopDest op) + 56 ≤ ofs base x

theorem slot_idx' {n : Nat} (h : n < 22) : slot (idx n).val = slot n := by
  simp only [idx, Nat.mod_eq_of_lt h]

variable {fld : Impl.X448.X86_64.Field} {C : List Reg} (hf : FieldOk fld C)

include hf in
theorem fop_frame {s : State} {base : Addr} (hs : Scr s base) (op : FOp) (hv : fopValid op)
    (hC : clob ⊆ C := by exact fun _ h => h) :
    WP isa (.block (fopCode fld op)) s fun t =>
      Keep base s t C ∧ E t.mem base = evalOp op (E s.mem base) ∧
        ∀ x, OutOf base x op → (ofs base x < ACC ∨ ACC + 112 ≤ ofs base x) → t.mem x = s.mem x := by
  cases op with
  | mul o a b =>
    obtain ⟨h1, h2, h3⟩ := hv
    simp only [fopCode, OutOf, fopDest, ← slot_idx' h1, ← slot_idx' h2, ← slot_idx' h3]
    exact WP.mono (hf.mul hs (slot_lt _) (slot_lt _) (slot_lt _)) fun _ ⟨h, e⟩ =>
      ⟨h.keep, by rw [E_update h.mem, e]; rfl, fun x h₁ h₂ => h.mem x h₁ h₂⟩
  | sqr o a =>
    obtain ⟨h1, h2⟩ := hv
    simp only [fopCode, OutOf, fopDest, ← slot_idx' h1, ← slot_idx' h2]
    exact WP.mono (hf.sqr hs (slot_lt _) (slot_lt _)) fun _ ⟨h, e⟩ =>
      ⟨h.keep, by rw [E_update h.mem, e]; rfl, fun x h₁ h₂ => h.mem x h₁ h₂⟩
  | add o a b =>
    obtain ⟨h1, h2, h3⟩ := hv
    simp only [fopCode, OutOf, fopDest, ← slot_idx' h1, ← slot_idx' h2, ← slot_idx' h3]
    exact WP.mono (Proof.X448.X86_64.add_ok hs (slot_lt _) (slot_lt _) (slot_lt _)) fun _ ⟨h, e⟩ =>
      ⟨h.keep.mono hC, by rw [E_update h.mem, e]; rfl, fun x h₁ h₂ => h.mem x h₁ h₂⟩
  | sub o a b =>
    obtain ⟨h1, h2, h3⟩ := hv
    simp only [fopCode, OutOf, fopDest, ← slot_idx' h1, ← slot_idx' h2, ← slot_idx' h3]
    exact WP.mono (Proof.X448.X86_64.sub_ok hs (slot_lt _) (slot_lt _) (slot_lt _)) fun _ ⟨h, e⟩ =>
      ⟨h.keep.mono hC, by rw [E_update h.mem, e]; rfl, fun x h₁ h₂ => h.mem x h₁ h₂⟩

include hf in
/-- A field program changes the slots as `evalOps`, and only the bytes of the slots it writes and
of the product's words. -/
theorem fieldCode_frame (ops : List FOp) (hv : ∀ op ∈ ops, fopValid op) {s : State} {base : Addr}
    (hs : Scr s base) (hC : clob ⊆ C := by exact fun _ h => h) (hd : .rdi ∉ C := by decide) :
    WP isa (.block (fieldCode fld ops)) s fun t =>
      Keep base s t C ∧ E t.mem base = evalOps ops (E s.mem base) ∧
        ∀ x, (∀ op ∈ ops, OutOf base x op) → (ofs base x < ACC ∨ ACC + 112 ≤ ofs base x) →
          t.mem x = s.mem x := by
  induction ops generalizing s with
  | nil => exact WP.block_nil ⟨Keep.refl _ _, rfl, fun _ _ _ => rfl⟩
  | cons op ops ih =>
    rw [fieldCode, List.flatMap_cons, WP.block_append_iff]
    refine WP.mono (fop_frame hf hs op (hv op List.mem_cons_self) hC) fun t ⟨ht, et, ft⟩ => ?_
    refine WP.mono (ih (fun o h => hv o (List.mem_cons_of_mem _ h)) (ht.scr hs hd))
      fun u ⟨hu, eu, fu⟩ => ⟨ht.trans hu, by rw [eu, et, evalOps, evalOps, List.foldl_cons], fun x hx ha => by
        rw [fu x (fun o h => hx o (List.mem_cons_of_mem _ h)) ha, ft x (hx op List.mem_cons_self) ha]⟩

/-- A function: its code between the saves and restores. -/
theorem fn_ok {l : List Instr} (hx : scalCode (.block l) = true) {s : State} {base : Addr} (hs : Scr s base)
    {Q : Mem → Prop} (h : ∀ {u : State}, Scr u base → u.mem = s.mem → WP isa (.block l) u fun t =>
      Keep base u t wclob ∧ Q t.mem) :
    WP isa (.block (saves ++ keepIn ++ l ++ keepOut ++ restores)) s fun t => Keep base s t pclob ∧ Q t.mem := by
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (saves_ok s) fun s₁ ⟨g₁, m₁, rd₁, wr₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (keepIn_ok s₁) fun s₂ ⟨g₂, m₂, rd₂, wr₂, x6, x7⟩ => ?_
  have hs₂ : Scr s₂ base := ⟨by rw [g₂, g₁]; exact hs.rdi, by rw [wr₂, wr₁]; exact hs.wr, hs.nowrap⟩
  rw [WP.block_append_iff]
  refine WP.mono (WP.vecKeep hx (h hs₂ (m₂.trans m₁))) fun s₃ ⟨⟨k₃, q₃⟩, x₃, _⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (keepOut_ok s₃) fun s₄ ⟨b₄, i₄, k₄⟩ => ?_
  refine WP.mono (restores_ok s₄) fun s₅ ⟨g₅, m₅, rd₅, wr₅⟩ => ?_
  refine ⟨⟨fun r hr => ?_, by rw [rd₅, k₄.2.2.1, k₃.rd, rd₂, rd₁], by rw [wr₅, k₄.2.2.2, k₃.wr, wr₂, wr₁], ?_⟩,
    by rw [m₅, k₄.2.1]; exact q₃⟩
  · have hk : r ∉ keptRegs := fun h => hr (by
      revert h; simp only [keptRegs, kept, pclob, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl | rfl) <;> simp)
    rw [g₅ r hk]
    by_cases h1 : r = .rbx
    · subst h1; rw [b₄, x₃, x6, g₁]
    by_cases h2 : r = .rsi
    · subst h2; rw [i₄, x₃, x7, g₁]
    rw [k₄.1 r (by simp [h1, h2]), k₃.gpr r (by simp_all [wclob, clob, pclob]), g₂, g₁]
  · intro x hx
    rw [m₅, k₄.2.1, k₃.mem x hx, m₂, m₁]

/-- The code running the field program `ops`, in place. -/
def fnWith (F : Impl.X448.X86_64.Field) (ops : List FOp) : Prog isa :=
  .block (saves ++ keepIn ++ fieldCode F ops ++ keepOut ++ restores)

theorem doubleFnWith_eq (F : Impl.X448.X86_64.Field) : doubleFnWith F = fnWith F doubleOps := by
  simp only [doubleFnWith, fnWith, inPlace, Item.flat, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc]

/-- A function running the field program `ops`: the registers but `clob` kept, the slots'
values `evalOps ops` of theirs, and memory changed only at the program's results and the
product's words. -/
theorem fnWith_ok {F : Impl.X448.X86_64.Field} (hf : FieldOk F wclob) (ops : List FOp)
    (hv : ∀ op ∈ ops, fopValid op) (hx : scalCode (.block (fieldCode F ops)) = true) {s : State} {base : Addr}
    (hs : Scr s base) :
    WP isa (fnWith F ops) s fun t =>
      Keep base s t pclob ∧ E t.mem base = evalOps ops (E s.mem base) ∧
        ∀ x, (∀ op ∈ ops, OutOf base x op) → (ofs base x < ACC ∨ ACC + 112 ≤ ofs base x) →
          t.mem x = s.mem x :=
  fn_ok (Q := fun m => E m base = evalOps ops (E s.mem base) ∧ ∀ x, (∀ op ∈ ops, OutOf base x op) →
      (ofs base x < ACC ∨ ACC + 112 ≤ ofs base x) → m x = s.mem x) hx hs fun {u} hu hm => by
    rw [← hm]; exact fieldCode_frame hf ops hv hu wclob_sub

/-! ## The programs' values -/

/-- `addWith` of a point with `Z = 1`, with `Z₁` for `Z₁ · 1`. -/
def addAffineWith (dd : Spec.X448.Fe) (p : Spec.Ed448.Point) (x y : Spec.X448.Fe) : Spec.Ed448.Point :=
  let b := p.Z * p.Z
  let c := p.X * x
  let d' := p.Y * y
  let e := dd * c * d'
  let f := b - e
  let g := b + e
  let h := (p.X + p.Y) * (x + y)
  ⟨p.Z * f * (h - c - d'), p.Z * g * (d' - c), f * g⟩

theorem addWith_affine (dd : Spec.X448.Fe) (p : Spec.Ed448.Point) (x y : Spec.X448.Fe) :
    addWith dd p ⟨x, y, 1⟩ = addAffineWith dd p x y := by
  simp only [addWith, addAffineWith, Fin.mul_one]

theorem addAffineOps_eval (e : Env) :
    pt (evalOps addAffineOps e) 3 4 5 = addWith (e 11) (pt e 0 1 2) ⟨e 8, e 9, 1⟩ := by
  rw [addWith_affine]; rfl

end VG.Proof.Ed448.X86_64.Point64

namespace VG.Proof.Ed448.X86_64.Point64

open VG VG.X86_64 VG.Impl.Ed448 VG.Impl.Ed448.X86_64 VG.Impl.Ed448.X86_64.Point64 VG.Proof.Ed448
open VG.Proof.X448.X86_64 (Scr E Keep)

/-- What the callers need of their point operations: each changes the slots as its field
program does, and nothing else but the registers `pclob` (so `rbx` is kept) and the memory in `[64, 1648)`.
The addition requires slot 11 to hold `d`, as its public contract already does. -/
structure PointOk (P : Ops) : Prop where
  dbl : ∀ {s : State} {base : Addr}, Scr s base →
    WP isa P.dbl s fun t => Keep base s t pclob ∧ E t.mem base = evalOps doubleOps (E s.mem base)
  add : ∀ {s : State} {base : Addr}, Scr s base → E s.mem base 11 = Spec.Ed448.d →
    WP isa P.add s fun t => Keep base s t pclob ∧ E t.mem base = evalOps addAffineOps (E s.mem base)

variable {P : Ops}

theorem PointOk.dblC (hP : PointOk P) {s : State} {base : Addr} (hs : Scr s base) :
    WP isa P.dbl s fun t => Keep base s t ∧ E t.mem base = evalOps doubleOps (E s.mem base) :=
  WP.mono (hP.dbl hs) fun _ ⟨k, e⟩ => ⟨k.mono pclob_sub, e⟩

theorem PointOk.addC (hP : PointOk P) {s : State} {base : Addr} (hs : Scr s base)
    (hd : E s.mem base 11 = Spec.Ed448.d) :
    WP isa P.add s fun t => Keep base s t ∧ E t.mem base = evalOps addAffineOps (E s.mem base) :=
  WP.mono (hP.add hs hd) fun _ ⟨k, e⟩ => ⟨k.mono pclob_sub, e⟩

end VG.Proof.Ed448.X86_64.Point64

namespace VG.Proof.Ed448.X86_64.Point64

open VG.Impl.Ed448.X86_64 VG.Proof.Ed448

theorem addAffineOps_keep (e : Fin 22 → Spec.X448.Fe) (i : Fin 22)
    (hi : i.val < 3 ∨ (6 ≤ i.val ∧ i.val < 13) ∨ i.val = 21) : evalOps addAffineOps e i = e i :=
  evalOps_keep _ _ _ fun op hop => by
    have : ∀ op ∈ addAffineOps, (3 ≤ fopDest op ∧ fopDest op < 6) ∨ (13 ≤ fopDest op ∧ fopDest op ≤ 20) := by
      decide
    have := this op hop
    omega_using [hi, this]

end VG.Proof.Ed448.X86_64.Point64
