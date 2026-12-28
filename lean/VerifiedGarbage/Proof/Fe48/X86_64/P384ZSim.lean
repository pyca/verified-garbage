module

public import VerifiedGarbage.Proof.Fe48.X86_64.Halves
public import VerifiedGarbage.Proof.Fe48.X86_64.Fld
public import VerifiedGarbage.Impl.Fe48.X86_64.P384ZCode

-- separate module: the halves' view holds for any code, and builds in parallel with the kernel's checks of the
-- columns (`P384Z`)

/-!
# P-384 on x86-64 with AVX512_IFMA: the halves of the 512-bit products

Each half of the vector registers, as `ymm` registers, with all else as it is (`zv`), is a state of its own, in which
the halves' code on `zmm` registers (`zOf`) does what the code on `ymm` registers does (`zsim`): each constant is in
both halves, so unlike `Wide.lean`'s and `Halves.lean`'s views, memory is the same in both.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384Z

open VG VG.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.P256.X86_64.Ifma
open VG.Impl.Fe48.X86_64.P384Z
open VG.Proof.Weierstrass (Unch)
open VG.Impl.Fe48.X86_64.Halves (wideO)
open VG.Proof.Fe48.X86_64.Halves (e5_fields narO_wideO)

/-- Half `h` of the vector registers, as `ymm` registers. -/
def zv (h : Nat) (s : State) : State := { Wide.view ⟨0, 0, 0, 0⟩ 0 h s with mem := s.mem }

section
variable {h : Nat}

theorem zv_vy (s : State) (r : VReg) : (zv h s).vy r = s.vz r (2 * h + 1) ++ s.vz r (2 * h) := by cases r <;> rfl

theorem zv_set (hh : h < 2) (s : State) (d : VReg) (L : Nat → BitVec 128) :
    zv h (s.setVz d (L 0) (L 1) (L 2) (L 3)) = (zv h s).setVy d (L (2 * h + 1) ++ L (2 * h)) := by
  have e := Wide.view_set (g := ⟨0, 0, 0, 0⟩) (base := 0) hh s d L
  unfold zv; rw [e]; cases d <;> rfl

theorem vm_setVz (s : State) (d : VReg) (a b c e : BitVec 128) : vm s (s.setVz d a b c e) = s.setVz d a b c e := by
  cases d <;> rfl

theorem vs_setVz (P : Par) (s : State) (d : VReg) (a b c e : BitVec 128) : Vs P s (s.setVz d a b c e) :=
  ⟨vm_setVz s d a b c e, by cases d <;> exact Unch.refl _ _ _⟩

theorem vs_zv (P : Par) (s : State) : Vs P s (zv h s) := ⟨rfl, Unch.refl _ _ _⟩

theorem setVy_mem (t : State) (d : VReg) (v : BitVec 256) (m : Mem) :
    ({ t with mem := m }).setVy d v = { t.setVy d v with mem := m } := by cases d <;> rfl

/-- An instruction of `wideO` reads and writes only vector registers. -/
theorem exec_mem {o : EOp} {o' : E5Op} (e : wideO o = some o') (t : State) (m : Mem) :
    o.exec { t with mem := m } = { o.exec t with mem := m } := by
  cases o <;> simp only [wideO, reduceCtorEq] at e <;> exact setVy_mem _ _ _ _

theorem e5_ok {o : EOp} {o' : E5Op} (e : wideO o = some o') (hh : h < 2) (s : State) :
    zv h (o'.exec s) = o.exec (zv h s) := by
  obtain ⟨d, L, eL⟩ := e5_fields o' s
  have e1 := Wide.narO_ok (g := ⟨0, 0, 0, 0⟩) (base := 0) hh (narO_wideO e) s
  have e2 : (o'.exec s).mem = s.mem := by rw [eL]; cases d <;> rfl
  show { Wide.view ⟨0, 0, 0, 0⟩ 0 h (o'.exec s) with mem := (o'.exec s).mem } = _
  rw [e1, e2, ← exec_mem e]
  rfl

theorem ld_ok {d : VReg} {m : MemOp} {s : State} {v : BitVec 256} (e : s.load256 (s.ea m) = some v) (hh : h < 2) :
    exec (.evLoad d m) (zv h s) = some (zv h (s.setVz d (v.extractLsb' 0 128) (v.extractLsb' 128 128)
      (v.extractLsb' 0 128) (v.extractLsb' 128 128))) := by
  show (s.load256 (s.ea m)).map (fun v => (zv h s).setVy d v) = _
  let L := X86_64.pick4 (v.extractLsb' 0 128) (v.extractLsb' 128 128) (v.extractLsb' 0 128) (v.extractLsb' 128 128)
  rw [e, show s.setVz d (v.extractLsb' 0 128) (v.extractLsb' 128 128) (v.extractLsb' 0 128) (v.extractLsb' 128 128) =
    s.setVz d (L 0) (L 1) (L 2) (L 3) from rfl, zv_set hh]
  rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;>
    exact congrArg (fun w => some ((zv _ s).setVy d w)) (VG.Proof.Bignum.X86_64.Ifma.extract_cat v).symm
end

/-- The instructions that `zOf` widens. -/
def okZ : Instr → Bool
  | .eop o => (wideO o).isSome
  | .evLoad .. => true
  | _ => false

theorem zOf_ok {P : Par} {i : Instr} (hi : okZ i = true) {s : State} (H : ∃ n, exec i (zv 0 s) = some n) :
    ∃ t, exec (zOf i) s = some t ∧ Vs P s t ∧ ∀ h < 2, exec i (zv h s) = some (zv h t) := by
  cases i with
  | eop o =>
    cases e : wideO o with
    | none => simp only [okZ, e, Option.isSome_none, Bool.false_eq_true] at hi
    | some o' =>
      obtain ⟨d, L, eL⟩ := e5_fields o' s
      refine ⟨o'.exec s, by simp only [zOf, e]; rfl, eL ▸ vs_setVz P s d _ _ _ _, fun h hh => ?_⟩
      exact congrArg some (e5_ok e hh s).symm
  | evLoad d m =>
    obtain ⟨n, hn⟩ := H
    have e0 : (s.load256 (s.ea m)).map (fun v => (zv 0 s).setVy d v) = some n := hn
    cases e : s.load256 (s.ea m) with
    | none => rw [e] at e0; cases e0
    | some v =>
      refine ⟨_, ?_, vs_setVz P s d _ _ _ _, fun h hh => ld_ok e hh⟩
      show (s.load256 (s.ea m)).map _ = _
      rw [e]; rfl
  | _ => simp only [okZ, Bool.false_eq_true] at hi

/-- The halves' code on `zmm` registers does in each half what the code on `ymm` registers does. -/
theorem zsim {P : Par} : ∀ {l : List Instr}, l.all okZ = true → ∀ {s : State} {Q : Nat → State → Prop},
    (∀ h < 2, WP isa (.block l) (zv h s) (Q h)) →
    WP isa (.block (l.map zOf)) s fun t => Vs P s t ∧ ∀ h < 2, Q h (zv h t)
  | [], _, s, _, H => WP.block_nil ⟨Vs.refl P s, fun h hh => WP.block_nil_iff.1 (H h hh)⟩
  | i :: l, hl, s, Q, H => by
    simp only [List.all_cons, Bool.and_eq_true] at hl
    obtain ⟨n0, e0, -⟩ := WP.block_cons_iff.1 (H 0 (by decide))
    obtain ⟨t, e1, f1, v1⟩ := zOf_ok (P := P) hl.1 ⟨n0, e0⟩
    refine WP.block_cons_iff.2 ⟨t, e1, WP.mono (zsim hl.2 fun h hh => ?_) fun u ⟨f2, q⟩ => ⟨f1.trans f2, q⟩⟩
    obtain ⟨n, e2, w⟩ := WP.block_cons_iff.1 (H h hh)
    have e3 : some n = some (zv h t) := e2.symm.trans (v1 h hh)
    cases e3
    exact w

end VG.Proof.Fe48.X86_64.P384Z
