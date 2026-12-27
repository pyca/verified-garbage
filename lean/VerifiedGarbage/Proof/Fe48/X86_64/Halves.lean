module

public import VerifiedGarbage.Proof.Fe48.X86_64.Wide
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# 512-bit code as two copies of 256-bit code

Each half of the `zmm` registers, with the halves of every 64-byte slot of the first `2 W` bytes of the working space as
the 32-byte slots of `W` bytes (`hview`), is a state of its own, in which `wideP V` does what `V` does (`wideP_ok`). Unlike
`Wide.lean`'s view, every offset is halved, so slots may be reached through pointer registers (`isPtr`), which hold offsets
from `rdi` in the real code and addresses in each half's. A program of the four-lane tree, proven on `ymm` registers, is
then proven for each half of its eight-lane copy.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.Halves

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64 VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.Wide VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64 VG.Proof.Mont VG.Proof.Mont.X86_64 VG.Proof.P256.X86_64.Ifma

variable {W : Nat} {base : Addr}

/-- The offset that half `h` has at its offset `v`. -/
def hs (h v : Nat) : Nat := 64 * (v / 32) + 32 * h + v % 32

/-- Half `h` of the first `2 W` bytes from `base`, as `W` bytes. -/
def hmem (base : Addr) (W h : Nat) (m : Mem) : Mem := fun x =>
  if ofs base x < W then m (off base (hs h (ofs base x))) else 0

theorem hmem_off {base : Addr} {W h : Nat} {m : Mem} {o : Nat} (ho : o < W) (hW : W < 2 ^ 64) :
    hmem base W h m (off base o) = m (off base (hs h o)) := by
  unfold hmem; rw [ofs_off' _ (by omega), ite_eq_left ho]

theorem off_sub {base : Addr} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (off base a - off base b).toNat = (a + 2 ^ 64 - b) % 2 ^ 64 := by
  simp only [off, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have := base.isLt
  generalize base.toNat = B at *
  rcases Nat.lt_or_ge (B + a) (2 ^ 64) with h1 | h1 <;> rcases Nat.lt_or_ge (B + b) (2 ^ 64) with h2 | h2
  all_goals first
    | rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; omega
    | rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega : B + b - 2 ^ 64 < 2 ^ 64)]; omega
    | rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega : B + a - 2 ^ 64 < 2 ^ 64), Nat.mod_eq_of_lt h2]; omega
    | rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega : B + a - 2 ^ 64 < 2 ^ 64), Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega : B + b - 2 ^ 64 < 2 ^ 64)]; omega

theorem hs_slot {h v i : Nat} (hv : v % 32 = 0) (hi : i < 32) : hs h (v + i) = 2 * v + 32 * h + i := by
  unfold hs; omega

theorem hmem_read {base : Addr} {W h : Nat} {m : Mem} {v : Nat} (hv : v % 32 = 0) (hvW : v + 32 ≤ W) (hW : 2 * W ≤ 2 ^ 64) :
    (hmem base W h m).readW (off base v) 256 = m.readW (off base (2 * v + 32 * h)) 256 :=
  readW_congr2 fun i hi => by
    rw [off, off, Offset.add_add, Offset.add_add]
    refine (hmem_off (by omega) (by omega)).trans ?_
    rw [hs_slot hv (by omega)]

theorem hs_lt {W h o : Nat} (hW : W % 32 = 0) (ho : o < W) (hh : h < 2) : hs h o < 2 * W := by
  unfold hs; omega

theorem hmem_write {base : Addr} {W h : Nat} {m : Mem} {v : Nat} (hv : v % 32 = 0) (hvW : v + 32 ≤ W) (hW : 2 * W ≤ 2 ^ 64)
    (hW32 : W % 32 = 0) (hh : h < 2) (V : BitVec 512) :
    hmem base W h (m.writeW (off base (2 * v)) V) = (hmem base W h m).writeW (off base v) (V.extractLsb' (256 * h) 256) := by
  funext x
  have hx : x = off base (ofs base x) := (off_ofs base x).symm
  have hlt : ofs base x < 2 ^ 64 := (x - base).isLt
  generalize ofs base x = o at hx hlt
  subst hx
  by_cases hin : v ≤ o ∧ o < v + 32
  · have e1 := writeW_byte (hmem base W h m) (off base v) (V.extractLsb' (256 * h) 256) (k := o - v) (by omega) (by omega)
    rw [off, Offset.add_add, show v + (o - v) = o by omega] at e1
    rw [e1, hmem_off (by omega) (by omega)]
    have e2 := writeW_byte m (off base (2 * v)) V (k := 32 * h + (o - v)) (by omega) (by omega)
    rw [off, Offset.add_add] at e2
    rw [show hs h o = 2 * v + (32 * h + (o - v)) by unfold hs; omega]
    refine e2.trans ?_
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [show 256 * h + (8 * (o - v) + i) = 8 * (32 * h + (o - v)) + i by omega]
    have : 8 * (o - v) + i < 256 := by omega
    simp only [this, decide_true, Bool.true_and]
  · rw [writeW_byte_off _ _ _ _ (by rw [off_sub hlt (by omega)]; omega)]
    unfold hmem
    rw [ofs_off' _ hlt]
    split
    · rename_i ho
      rw [writeW_byte_off _ _ _ _ (by rw [off_sub (by have := hs_lt hW32 ho hh; omega) (by omega)]; unfold hs; omega)]
    · rfl

/-! ## The state of a half -/

/-- The registers that hold offsets in the working space (`base` plus them in a half). -/
def isPtr : Reg → Bool
  | .r8 | .r9 | .rdx | .r10 | .r11 => true
  | _ => false

/-- The opmask registers whose bits 7:4 are bits 3:0. -/
def symK : KReg → Bool
  | .k2 | .k3 | .k4 | .k5 | .k6 | .k7 => true
  | _ => false

def Sym (x : BitVec 64) : Prop := ∀ j < 4, x.getLsbD (4 + j) = x.getLsbD j

/-- Half `h` of the state: of each `zmm` register, lanes `2 h` and `2 h + 1`; of memory, `hmem`; the pointers plus
`base`; the low four bits of `rax` and the opmask registers. -/
def hview (base : Addr) (W h : Nat) (s : State) : State :=
  { view ⟨0, 0, 0, 0⟩ base h s with
    gpr := fun r => if isPtr r then base + s.gpr r else if r = .rax then s.gpr r &&& 15 else s.gpr r
    kreg := fun k => s.kreg k &&& 15
    mem := hmem base W h s.mem
    rd := []
    wr := [⟨base, W⟩] }

structure At (W : Nat) (base : Addr) (s : State) : Prop where
  scr : Scr s base (2 * W)
  ptr : ∀ p, isPtr p = true → (s.gpr p).toNat % 32 = 0
  sym : ∀ k, symK k = true → Sym (s.kreg k)
  rax : Sym (s.gpr .rax)

section
variable {base : Addr} {W h : Nat}

theorem hview_vy (s : State) (r : VReg) : (hview base W h s).vy r = s.vz r (2 * h + 1) ++ s.vz r (2 * h) := by
  cases r <;> rfl

theorem hview_vz_set (hh : h < 2) (s : State) (d : VReg) (L : Nat → BitVec 128) :
    hview base W h (s.setVz d (L 0) (L 1) (L 2) (L 3)) = (hview base W h s).setVy d (L (2 * h + 1) ++ L (2 * h)) := by
  have e := view_set (g := ⟨0, 0, 0, 0⟩) (base := base) hh s d L
  unfold hview
  rw [e]
  cases d <;> rfl

theorem hview_exec (hh : h < 2) {s s' : State} {d : VReg} (L : Nat → BitVec 128) {v : BitVec 256}
    (e : s' = s.setVz d (L 0) (L 1) (L 2) (L 3)) (ev : L (2 * h + 1) ++ L (2 * h) = v) :
    hview base W h s' = (hview base W h s).setVy d v := by rw [e, ← ev]; exact hview_vz_set hh s d L

theorem hview_ea (s : State) (m : MemOp) (hi : m.index = none) :
    (hview base W h s).ea m = (if isPtr m.base then base + s.gpr m.base else if m.base = .rax then s.gpr m.base &&& 15 else s.gpr m.base) +
      BitVec.ofInt 64 m.disp := by
  simp only [State.ea, hi]; rfl

end

/-! ## Memory operands -/

/-- The operand that both halves access through for a half's operand: `[rdi + 2 d]` for `[rdi + d]`, and
`[rdi + 2 p + 2 d]` for `[p + d]`. -/
def wideM (m : MemOp) : MemOp :=
  if m.base = .rdi then { base := .rdi, disp := 2 * m.disp } else { base := .rdi, index := some m.base, scale := 2, disp := 2 * m.disp }

def okM (m : MemOp) : Bool :=
  m.index == none && (m.base == .rdi || isPtr m.base) && decide (0 ≤ m.disp) && decide (m.disp % 32 = 0)

theorem add_sub_left (a b : BitVec 64) : a + b - a = b := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub]; omega

theorem two_mul_ofNat (x : BitVec 64) : BitVec.ofNat 64 (2 * x.toNat) = x + x := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, BitVec.toNat_add]; omega

section
variable {base : Addr} {W h : Nat}

theorem ea_wide {s : State} (hs : At W base s) {m : MemOp} (hm : okM m = true) :
    ((hview base W h s).ea m - base).toNat % 32 = 0 ∧
      s.ea (wideM m) = off base (2 * ((hview base W h s).ea m - base).toNat) := by
  simp only [okM, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨⟨hi, hb⟩, hd0⟩, hd⟩ := hm
  obtain ⟨d, hdd⟩ : ∃ d : Nat, m.disp = d := ⟨m.disp.toNat, by omega⟩
  rw [hview_ea _ _ hi, hdd, BitVec.ofInt_natCast]
  have h32 : d % 32 = 0 := by omega
  rcases hb with hb | hb
  · have hp : isPtr Reg.rdi = false := rfl
    simp only [hp, hb, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, hs.scr.rdi, add_sub_left, wideM,
      State.ea, hdd, show ((2 : Int) * (d : Int)) = ((2 * d : Nat) : Int) by omega, BitVec.ofInt_natCast, off]
    refine ⟨by rw [BitVec.toNat_ofNat]; omega, ?_⟩
    rw [two_mul_ofNat]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · have hr : m.base ≠ .rdi := by intro e; rw [e] at hb; cases hb
    simp only [hb, ↓reduceIte, wideM, hr, State.ea, hs.scr.rdi, hdd,
      show ((2 : Int) * (d : Int)) = ((2 * d : Nat) : Int) by omega, BitVec.ofInt_natCast, off]
    have hp := hs.ptr _ hb
    rw [BitVec.add_assoc, add_sub_left, two_mul_ofNat]
    refine ⟨by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega, ?_⟩
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega

end

/-! ## Instructions -/

/-- The instruction on `zmm` registers that does in each half what `o` does. -/
def wideO : EOp → Option E5Op
  | .bin o d a b => some (.bin o d a b)
  | .shift o d a n => some (.shift o d a n)
  | .vpermq d a o => some (.vpermq d a o)
  | .vpmadd52 h d a b => some (.vpmadd52 h d a b)
  | .vpternlogq d a b n => some (.vpternlogq d a b n)
  | .vpsraq d a n => some (.vpsraq d a n)
  | .vmovdqa64 d a => some (.vmovdqa64 d a)
  | _ => none

theorem narO_wideO {o : EOp} {o' : E5Op} (e : wideO o = some o') : narO o' = some o := by
  cases o <;> (simp only [wideO, Option.some.injEq, reduceCtorEq] at e) <;> (subst e; rfl)

/-- Where the offsets in pointers and the masks are kept. -/
structure Fr (W : Nat) (base : Addr) (s t : State) : Prop where
  keep : KeepRegs [.r8, .r9, .rdx, .r10, .r11, .rax, .rcx] s t
  mem : Unch base [(0, 2 * W)] s.mem t.mem

theorem Fr.refl (s : State) : Fr W base s s := ⟨⟨fun _ _ => rfl, rfl, rfl⟩, Unch.refl _ _ _⟩
theorem Fr.trans {s t u : State} (a : Fr W base s t) (b : Fr W base t u) : Fr W base s u :=
  ⟨⟨fun r hr => (b.keep.gpr r hr).trans (a.keep.gpr r hr), b.keep.rd.trans a.keep.rd, b.keep.wr.trans a.keep.wr⟩,
    (a.mem.trans b.mem).mono (by simp)⟩

section
variable {base : Addr} {W : Nat}

theorem At.setVz {s : State} (hs : At W base s) (d : VReg) (a b c e : BitVec 128) : At W base (s.setVz d a b c e) := by
  cases d <;> exact ⟨⟨hs.scr.rdi, hs.scr.wr, hs.scr.nowrap⟩, hs.ptr, hs.sym, hs.rax⟩

theorem Fr.setVz (s : State) (d : VReg) (a b c e : BitVec 128) : Fr W base s (s.setVz d a b c e) := by
  cases d <;> exact ⟨⟨fun _ _ => rfl, rfl, rfl⟩, Unch.refl _ _ _⟩

/-- What a half's instruction on vectors leaves of the rest of the state. -/
theorem exec_rep {o : EOp} {o' : E5Op} (e : wideO o = some o') (t : State) (G : Reg → BitVec 64) (K : KReg → BitVec 64) (M : Mem)
    (R Wr : List Region) : o.exec { t with gpr := G, kreg := K, mem := M, rd := R, wr := Wr } =
      { o.exec t with gpr := G, kreg := K, mem := M, rd := R, wr := Wr } := by
  cases o with
  | bin _ d _ _ => cases d <;> rfl
  | shift _ d _ _ => cases d <;> rfl
  | vpermq d _ _ => cases d <;> rfl
  | vpmadd52 _ d _ _ => cases d <;> rfl
  | vpternlogq d _ _ _ => cases d <;> rfl
  | vpsraq d _ _ => cases d <;> rfl
  | vmovdqa64 d _ => cases d <;> rfl
  | _ => simp only [wideO, reduceCtorEq] at e

theorem e5_fields (o : E5Op) (s : State) : ∃ (d : VReg) (L : Nat → BitVec 128), o.exec s = s.setVz d (L 0) (L 1) (L 2) (L 3) := by
  cases o <;> exact ⟨_, fun i => [_, _, _, _].getD i 0, rfl⟩

theorem eop_ok {o : EOp} {o' : E5Op} (e : wideO o = some o') {s : State} (hs : At W base s) :
    ∃ t, exec (.e5op o') s = some t ∧ At W base t ∧ Fr W base s t ∧ ∀ h < 2, exec (.eop o) (hview base W h s) = some (hview base W h t) := by
  refine ⟨_, rfl, ?_, ?_, fun h hh => ?_⟩
  · cases o' <;> exact hs.setVz _ _ _ _ _
  · cases o' <;> exact Fr.setVz _ _ _ _ _ _
  · have := narO_ok (g := ⟨0, 0, 0, 0⟩) (base := base) hh (narO_wideO e) s
    show some _ = some _
    congr 1
    unfold hview
    rw [this, exec_rep e]
    obtain ⟨d, L, eL⟩ := e5_fields o' s
    rw [eL]
    cases d <;> rfl
end

section
variable {base : Addr} {W : Nat}

theorem hview_ea0 (s : State) (m : MemOp) (h : Nat) : (hview base W h s).ea m = (hview base W 0 s).ea m := rfl

/-- An access of a half, in its bytes. -/
theorem acc_ok {s : State} {a : Addr} {n : Nat} (h : InRegions ((hview base W 0 s).rd ++ (hview base W 0 s).wr) a n) :
    a = off base (ofs base a) ∧ ofs base a + n ≤ W := by
  obtain ⟨r, hr, hc⟩ := h
  simp only [hview, List.nil_append, List.mem_singleton] at hr
  subst hr
  exact ⟨(off_ofs base a).symm, hc⟩

theorem At.setMem {s : State} (hs : At W base s) (M : Mem) : At W base (s.setMem M) :=
  ⟨⟨hs.scr.rdi, hs.scr.wr, hs.scr.nowrap⟩, hs.ptr, hs.sym, hs.rax⟩

theorem hview_setMem (s : State) (M : Mem) (h : Nat) : hview base W h (s.setMem M) = (hview base W h s).setMem (hmem base W h M) := rfl

theorem load_ok (hW : 2 * W ≤ 2 ^ 64) {d : VReg} {m : MemOp} (hm : okM m = true) {s : State} (hs : At W base s) {n : State}
    (e0 : exec (.evLoad d m) (hview base W 0 s) = some n) :
    ∃ t, exec (.e5Load d (wideM m)) s = some t ∧ At W base t ∧ Fr W base s t ∧
      ∀ h < 2, exec (.evLoad d m) (hview base W h s) = some (hview base W h t) := by
  have hr : InRegions ((hview base W 0 s).rd ++ (hview base W 0 s).wr) ((hview base W 0 s).ea m) 32 := by
    by_contra hc
    have : exec (.evLoad d m) (hview base W 0 s) = none := by
      show (State.load256 _ _).map _ = _
      rw [State.load256, ite_eq_right hc]; rfl
    rw [this] at e0; cases e0
  obtain ⟨ha, hb⟩ := acc_ok hr
  obtain ⟨h32, hea⟩ := ea_wide (h := 0) hs hm
  simp only [ofs] at ha hb
  generalize ((hview base W 0 s).ea m - base).toNat = v at ha hb h32 hea
  have hr5 : InRegions (s.rd ++ s.wr) (off base (2 * v)) 64 := in_rd hs.scr (by omega) (by decide)
  generalize hV : s.mem.readW (off base (2 * v)) 512 = V
  have e1 : exec (.e5Load d (wideM m)) s = some (s.setVz d (V.extractLsb' 0 128) (V.extractLsb' 128 128) (V.extractLsb' 256 128) (V.extractLsb' 384 128)) := by
    show (State.load512 _ _).map _ = _
    rw [State.load512, hea, ite_eq_left hr5, ← hV]; rfl
  refine ⟨_, e1, hs.setVz _ _ _ _ _, .setVz _ _ _ _ _ _, fun h hh => ?_⟩
  rw [show hview base W h (s.setVz d (V.extractLsb' 0 128) (V.extractLsb' 128 128) (V.extractLsb' 256 128) (V.extractLsb' 384 128)) =
    (hview base W h s).setVy d (V.extractLsb' (256 * h) 256) from hview_exec hh (X86_64.pick4 _ _ _ _) rfl (cat4 V hh)]
  show (State.load256 _ _).map _ = _
  rw [State.load256, hview_ea0, ite_eq_left (show InRegions ((hview base W h s).rd ++ (hview base W h s).wr) _ 32 from hr), ha]
  show some ((hview base W h s).setVy d ((hmem base W h s.mem).readW (off base v) 256)) = _
  rw [hmem_read h32 hb hW, ← hV, half_read _ _ _ hh, off, off, Offset.add_add]

theorem store_ok (hW : 2 * W ≤ 2 ^ 64) (hW32 : W % 32 = 0) {r : VReg} {m : MemOp} (hm : okM m = true) {s : State} (hs : At W base s) {n : State}
    (e0 : exec (.evStore m r) (hview base W 0 s) = some n) :
    ∃ t, exec (.e5Store (wideM m) r) s = some t ∧ At W base t ∧ Fr W base s t ∧
      ∀ h < 2, exec (.evStore m r) (hview base W h s) = some (hview base W h t) := by
  have hr : InRegions (hview base W 0 s).wr ((hview base W 0 s).ea m) 32 := by
    by_contra hc
    have : exec (.evStore m r) (hview base W 0 s) = none := by
      show State.store256 _ _ _ = _
      rw [State.store256, ite_eq_right hc]
    rw [this] at e0; cases e0
  obtain ⟨ha, hb⟩ := acc_ok (by obtain ⟨q, hq, hc⟩ := hr; exact ⟨q, List.mem_append_right _ hq, hc⟩)
  obtain ⟨h32, hea⟩ := ea_wide (h := 0) hs hm
  simp only [ofs] at ha hb
  generalize ((hview base W 0 s).ea m - base).toNat = v at ha hb h32 hea
  have hw5 : InRegions s.wr (off base (2 * v)) 64 := in_wr hs.scr (by omega) (by decide)
  generalize hV : s.vz r 3 ++ s.vz r 2 ++ s.vz r 1 ++ s.vz r 0 = V
  have e1 : exec (.e5Store (wideM m) r) s = some (s.setMem (s.mem.writeW (off base (2 * v)) V)) := by
    show s.store512 _ _ = _
    rw [State.store512_eq, hea, ite_eq_left hw5, hV]
  refine ⟨_, e1, hs.setMem _, ⟨⟨fun _ _ => rfl, rfl, rfl⟩, (wr_unch (w := 512) _ _ (by omega)).cover ?_⟩, fun h hh => ?_⟩
  · simp only [List.mem_singleton, forall_eq, exists_eq_left]; omega
  · rw [hview_setMem, hmem_write h32 hb hW hW32 hh, ← hV, half_app _ _ _ _ hh]
    show State.store256 _ _ _ = _
    rw [State.store256_eq, hview_ea0, ite_eq_left (show InRegions (hview base W h s).wr _ 32 from hr), ha, hview_vy]
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;> rfl

end

/-! ## Masked additions -/

theorem qword_maskLane (m : BitVec 64) (u w : BitVec 128) {i q : Nat} (hi : i < 4) (hq : q < 2) :
    qword (maskLane 8 m u w i) q = if m.getLsbD (2 * i + q) then qword u q else qword w q := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have e1 : (16 * i + (64 * q + b) / 8) / 8 = 2 * i + q := by omega
  have e2 : 64 * q + b = 8 * ((64 * q + b) / 8) + (64 * q + b) % 8 := by omega
  simp only [qword, maskLane, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
  rw [e2, VG.X86_64.getLsbD_ofBytes _ (show (64 * q + b) / 8 < 16 by omega) (Nat.mod_lt _ (by decide)), e1]
  split <;> simp only [byte, BitVec.getLsbD_extractLsb', Nat.mod_lt _ (show 8 > 0 by decide),
    decide_true, Bool.true_and, ← e2, hb]

theorem qword_app0 (x y : BitVec 64) : qword (x ++ y) 0 = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [qword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]; simp [hi]

theorem qword_app1 (x y : BitVec 64) : qword (x ++ y) 1 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [qword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  simp [show ¬ (64 * 1 + i < 64) by omega, hi]

theorem split128 (x : BitVec 128) : x = qword x 1 ++ qword x 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  split
  · rename_i h; simp only [qword, BitVec.getLsbD_extractLsb', h, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add]
  · rename_i h; simp only [qword, BitVec.getLsbD_extractLsb', show i - 64 < 64 by omega, decide_true, Bool.true_and]
    congr 1; omega

theorem ext_app (X1 X0 : BitVec 128) :
    (X1 ++ X0).extractLsb' 0 64 = qword X0 0 ∧ (X1 ++ X0).extractLsb' 64 64 = qword X0 1 ∧
      (X1 ++ X0).extractLsb' 128 64 = qword X1 0 ∧ (X1 ++ X0).extractLsb' 192 64 = qword X1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals apply BitVec.eq_of_getLsbD_eq
  all_goals intro i hi
  all_goals simp only [qword, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_left (by omega)]
  · have : ¬ (128 + i < 128) := by omega
    simp only [this, ↓reduceIte, Nat.add_sub_cancel_left]
    simp [show i < 128 by omega]
  · have : ¬ (192 + i < 128) := by omega
    simp only [this, ↓reduceIte, show 192 + i - 128 = 64 + i by omega]

theorem qword256_cat (a b c d : BitVec 64) {k : Nat} (hk : k < 4) :
    qword256 (a ++ b ++ c ++ d) k = if k = 0 then d else if k = 1 then c else if k = 2 then b else a := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
  have e : (a ++ b ++ c ++ d).toNat = ((a.toNat * 2 ^ 64 + b.toNat) * 2 ^ 64 + c.toNat) * 2 ^ 64 + d.toNat := by
    rw [BitVec.toNat_append, BitVec.toNat_append, BitVec.toNat_append,
      ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, ← Nat.shiftLeft_add_eq_or_of_lt c.isLt,
      ← Nat.shiftLeft_add_eq_or_of_lt d.isLt]
    simp only [Nat.shiftLeft_eq]
  simp only [qword256, BitVec.extractLsb'_toNat, e, Nat.shiftRight_eq_div_pow]
  rcases cases4 hk with rfl | rfl | rfl | rfl <;> simp <;> omega_using []

def eQ (sub : Bool) (u w : BitVec 128) : BitVec 128 := (if sub then XBinOp.psubq else XBinOp.paddq).eval u w

theorem qword_eQ (sub : Bool) (u w : BitVec 128) (q : Nat) (hq : q < 2) :
    qword (eQ sub u w) q = if sub then qword u q - qword w q else qword u q + qword w q := by
  cases sub
  · show qword ((qword u 1 + qword w 1) ++ (qword u 0 + qword w 0)) q = _
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> simp only [qword_app0, qword_app1] <;> rfl
  · show qword ((qword u 1 - qword w 1) ++ (qword u 0 - qword w 0)) q = _
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> simp only [qword_app0, qword_app1] <;> rfl

theorem mask_half {sub : Bool} {K : BitVec 64} (hK : Sym K) (x y z : Nat → BitVec 128) {h : Nat} (hh : h < 2) :
    maskLane 8 K (eQ sub (y (2 * h + 1)) (z (2 * h + 1))) (x (2 * h + 1)) (2 * h + 1) ++
        maskLane 8 K (eQ sub (y (2 * h)) (z (2 * h))) (x (2 * h)) (2 * h) =
      maskArithQ sub (K &&& 15) (x (2 * h + 1) ++ x (2 * h)) (y (2 * h + 1) ++ y (2 * h)) (z (2 * h + 1) ++ z (2 * h)) := by
  apply qword256_ext; intro j hj
  have b15 : ∀ j < 4, (K &&& 15).getLsbD j = K.getLsbD j := fun j hj => by
    rw [BitVec.getLsbD_and]; rcases cases4 hj with rfl | rfl | rfl | rfl <;> simp
  rw [maskArithQ, qword256_cat _ _ _ _ hj]
  have E := ext_app (maskLane 8 K (eQ sub (y (2 * h + 1)) (z (2 * h + 1))) (x (2 * h + 1)) (2 * h + 1))
    (maskLane 8 K (eQ sub (y (2 * h)) (z (2 * h))) (x (2 * h)) (2 * h))
  have Ex := ext_app (x (2 * h + 1)) (x (2 * h))
  have Ey := ext_app (y (2 * h + 1)) (y (2 * h))
  have Ez := ext_app (z (2 * h + 1)) (z (2 * h))
  have s4 := hK 2; have s5 := hK 3; have s6 := hK 0; have s7 := hK 1
  simp only [Nat.reduceAdd, Nat.reduceLT, forall_const] at s4 s5 s6 s7
  rcases cases4 hj with rfl | rfl | rfl | rfl <;> rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;>
    simp only [qword256, Nat.mul_zero, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd, ↓reduceIte, E.1, E.2.1, E.2.2.1, E.2.2.2,
      Ex.1, Ex.2.1, Ex.2.2.1, Ex.2.2.2, Ey.1, Ey.2.1, Ey.2.2.1, Ey.2.2.2, Ez.1, Ez.2.1, Ez.2.2.1, Ez.2.2.2,
      qword_maskLane _ _ _ (show 0 < 4 by decide) (show 0 < 2 by decide), qword_maskLane _ _ _ (show 1 < 4 by decide) (show 1 < 2 by decide),
      qword_maskLane _ _ _ (show 1 < 4 by decide) (show 0 < 2 by decide), qword_maskLane _ _ _ (show 0 < 4 by decide) (show 1 < 2 by decide),
      qword_maskLane _ _ _ (show 2 < 4 by decide) (show 0 < 2 by decide), qword_maskLane _ _ _ (show 2 < 4 by decide) (show 1 < 2 by decide),
      qword_maskLane _ _ _ (show 3 < 4 by decide) (show 0 < 2 by decide), qword_maskLane _ _ _ (show 3 < 4 by decide) (show 1 < 2 by decide),
      qword_eQ _ _ _ 0 (by decide), qword_eQ _ _ _ 1 (by decide), s4, s5, s6, s7, b15 0 (by decide), b15 1 (by decide),
      b15 2 (by decide), b15 3 (by decide), Nat.reduceEqDiff]

section
variable {base : Addr} {W : Nat}

theorem kadd_ok {sub : Bool} {d a b : VReg} {k : KReg} (hk : symK k = true) {s : State} (hs : At W base s) :
    ∃ t, exec (.ekop (.bin (if sub then .vpsubq else .vpaddq) a b) d k false) s = some t ∧ At W base t ∧ Fr W base s t ∧
      ∀ h < 2, exec (.kAddSub sub d k a b) (hview base W h s) = some (hview base W h t) := by
  have hK := hs.sym k hk
  have ek : ∀ (t : State), exec (.ekop (.bin (if sub then .vpsubq else .vpaddq) a b) d k false) t =
      some (t.setVz d (maskLane 8 (t.kreg k) (eQ sub (t.vz a 0) (t.vz b 0)) (t.vz d 0) 0)
        (maskLane 8 (t.kreg k) (eQ sub (t.vz a 1) (t.vz b 1)) (t.vz d 1) 1)
        (maskLane 8 (t.kreg k) (eQ sub (t.vz a 2) (t.vz b 2)) (t.vz d 2) 2)
        (maskLane 8 (t.kreg k) (eQ sub (t.vz a 3) (t.vz b 3)) (t.vz d 3) 3)) := fun t => by
    cases k <;> simp only [symK, reduceCtorEq] at hk <;> cases sub <;> rfl
  have ev : ∀ (v : State), exec (.kAddSub sub d k a b) v = some (v.setVy d (maskArithQ sub (v.kreg k) (v.vy d) (v.vy a) (v.vy b))) :=
    fun v => by cases k <;> simp only [symK, reduceCtorEq] at hk <;> rfl
  refine ⟨_, ek s, hs.setVz _ _ _ _ _, .setVz _ _ _ _ _ _, fun h hh => ?_⟩
  rw [ev, hview_exec hh (fun i => maskLane 8 (s.kreg k) (eQ sub (s.vz a i) (s.vz b i)) (s.vz d i) i) rfl
    (mask_half hK (s.vz d) (s.vz a) (s.vz b) hh), hview_vy, hview_vy, hview_vy]
  rfl

end

/-! ## Instructions on general registers -/

section
variable {base : Addr} {W h : Nat}

theorem hview_setReg (s : State) (r : Reg) (x : BitVec 64) :
    hview base W h (s.setReg r x) = (hview base W h s).setReg r (if isPtr r then base + x else if r = .rax then x &&& 15 else x) := by
  simp only [hview, State.setReg, State.mk.injEq]
  refine ⟨funext fun r' => ?_, ?_⟩
  · by_cases e : r' = r
    · subst e; simp
    · simp only [e, ↓reduceIte]
  · repeat (first | exact rfl | exact trivial | refine ⟨rfl, ?_⟩ | refine ⟨trivial, ?_⟩)

theorem hview_setFlags (s : State) (a b c d : Option Bool) : hview base W h (s.setFlags a b c d) = (hview base W h s).setFlags a b c d := rfl

theorem hview_setK (s : State) (k : KReg) (x : BitVec 64) : hview base W h (s.setK k x) = (hview base W h s).setK k (x &&& 15) := by
  simp only [hview, State.setK, State.mk.injEq]
  repeat (first | exact rfl | exact trivial | refine ⟨rfl, ?_⟩ | refine ⟨trivial, ?_⟩)
  refine ⟨funext fun k' => ?_, ?_⟩
  · by_cases e : k' = k
    · subst e; simp
    · simp only [e, ↓reduceIte]
  · repeat (first | exact rfl | exact trivial | refine ⟨rfl, ?_⟩ | refine ⟨trivial, ?_⟩)

theorem sym17 : ∀ m : Fin 16, Sym (BitVec.ofNat 64 (17 * m.val)) ∧ BitVec.ofNat 64 (17 * m.val) &&& 15 = BitVec.ofNat 64 m.val := by
  intro m
  refine ⟨fun j hj => ?_, ?_⟩
  · revert j; revert m; decide
  · revert m; decide

theorem kmovw_and (x : BitVec 64) : kmovw (x &&& 15) = kmovw x &&& 15 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [kmovw, BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
  by_cases h : i < 16 <;> simp [h, Bool.and_assoc]

theorem sym_kmovw {x : BitVec 64} (h : Sym x) : Sym (kmovw x) := fun j hj => by
  simp only [kmovw, BitVec.getLsbD_setWidth]
  simp only [show 4 + j < 16 by omega, show j < 16 by omega, decide_true, Bool.true_and, show 4 + j < 64 by omega, show j < 64 by omega]
  exact h j hj

end

section
variable {base : Addr} {W : Nat}

/-- The registers the code changes. -/
def chg : List Reg := [.r8, .r9, .rdx, .r10, .r11, .rax, .rcx]

theorem At.setReg {s : State} (hs : At W base s) {r : Reg} (hr : r ≠ .rdi) {x : BitVec 64} (hp : isPtr r = true → x.toNat % 32 = 0)
    (ha : r = .rax → Sym x) : At W base (s.setReg r x) := by
  refine ⟨⟨by simp only [State.setReg, Ne.symm hr, ↓reduceIte]; exact hs.scr.rdi, hs.scr.wr, hs.scr.nowrap⟩, fun q hq => ?_, hs.sym, ?_⟩
  · simp only [State.setReg]; split
    · subst q; exact hp hq
    · exact hs.ptr q hq
  · simp only [State.setReg]; split
    · rename_i e; exact ha e.symm
    · exact hs.rax

theorem Fr.setReg (s : State) {r : Reg} (hr : r ∈ chg) (x : BitVec 64) : Fr W base s (s.setReg r x) :=
  ⟨⟨fun q hq => by simp only [State.setReg]; rw [ite_eq_right (by rintro rfl; exact hq hr)], rfl, rfl⟩, Unch.refl _ _ _⟩

theorem setWidth_ofNat32 {a : Nat} (ha : a < 2 ^ 32) : (BitVec.ofNat 32 a).setWidth 64 = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem lea_ok {p : Reg} (hp : isPtr p = true) {a : Nat} (ha : a % 32 = 0) (ha' : a < 2 ^ 31) {s : State} (hs : At W base s) :
    ∃ t, exec (.mov32 p (.imm (BitVec.ofNat 32 a))) s = some t ∧ At W base t ∧ Fr W base s t ∧
      ∀ h < 2, exec (.lea p (at_ .rdi a)) (hview base W h s) = some (hview base W h t) := by
  have hrdi : p ≠ .rdi := by rintro rfl; cases hp
  have hrax : p ≠ .rax := by rintro rfl; cases hp
  refine ⟨s.setReg p (BitVec.ofNat 64 a), by show some (s.setReg32 _ _) = _; rw [State.setReg32, setWidth_ofNat32 (by omega)],
    hs.setReg hrdi (fun _ => by rw [BitVec.toNat_ofNat]; omega) (fun e => absurd e hrax), .setReg _ ?_ _, fun h hh => ?_⟩
  · revert hp; cases p <;> simp [isPtr, chg]
  · rw [hview_setReg, ite_eq_left hp]
    show some ((hview base W h s).setReg p ((hview base W h s).ea (at_ .rdi a))) = _
    rw [hview_ea _ _ rfl]
    simp only [at_, show isPtr .rdi = false from rfl, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, hs.scr.rdi,
      BitVec.ofInt_natCast]

theorem rax_ok {m : Nat} (hm : m < 16) {s : State} (hs : At W base s) :
    ∃ t, exec (.mov32 .rax (.imm (BitVec.ofNat 32 (17 * m)))) s = some t ∧ At W base t ∧ Fr W base s t ∧
      ∀ h < 2, exec (.mov32 .rax (.imm (BitVec.ofNat 32 m))) (hview base W h s) = some (hview base W h t) := by
  have e := sym17 ⟨m, hm⟩
  refine ⟨s.setReg .rax (BitVec.ofNat 64 (17 * m)), by show some (s.setReg32 _ _) = _; rw [State.setReg32, setWidth_ofNat32 (by omega)],
    hs.setReg (by decide) (fun h => by cases h) (fun _ => e.1), .setReg _ (by decide) _, fun h hh => ?_⟩
  rw [hview_setReg]
  show some ((hview base W h s).setReg32 _ _) = _
  rw [State.setReg32, setWidth_ofNat32 (by omega)]
  simp only [show isPtr .rax = false from rfl, Bool.false_eq_true, ↓reduceIte, e.2]

theorem kmov_ok {k : KReg} (_hk : symK k = true) {s : State} (hs : At W base s) :
    ∃ t, exec (.kmovwK k .rax) s = some t ∧ At W base t ∧ Fr W base s t ∧
      ∀ h < 2, exec (.kmovwK k .rax) (hview base W h s) = some (hview base W h t) := by
  refine ⟨s.setK k (kmovw (s.gpr .rax)), rfl, ⟨⟨hs.scr.rdi, hs.scr.wr, hs.scr.nowrap⟩, hs.ptr, fun q hq => ?_, hs.rax⟩,
    ⟨⟨fun _ _ => rfl, rfl, rfl⟩, Unch.refl _ _ _⟩, fun h hh => ?_⟩
  · simp only [State.setK]; split
    · exact sym_kmovw hs.rax
    · exact hs.sym q hq
  · rw [hview_setK]
    show some ((hview base W h s).setK k (kmovw (s.gpr .rax &&& 15))) = _
    rw [kmovw_and]

theorem rcx_ok (v : BitVec 32) {s : State} (hs : At W base s) :
    ∃ t, exec (.mov32 .rcx (.imm v)) s = some t ∧ At W base t ∧ Fr W base s t ∧
      ∀ h < 2, exec (.mov32 .rcx (.imm v)) (hview base W h s) = some (hview base W h t) := by
  refine ⟨_, rfl, hs.setReg (by decide) (fun h => by cases h) (fun h => by cases h), .setReg _ (by decide) _, fun h hh => ?_⟩
  show some ((hview base W h s).setReg32 _ _) = some (hview base W h (s.setReg32 _ _))
  rw [State.setReg32, State.setReg32, hview_setReg]
  rfl

end

section
variable {base : Addr} {W : Nat}

/-- The end of a limb loop's body: the pointer to the next limb, and the count. -/
def tailV : List Instr := [.alu .add .r11 (.imm 32), .alu .sub .rcx (.imm 1)]
def tailZ : List Instr := [.lea .r11 { base := .r11, disp := 32 }, .alu .sub .rcx (.imm 1)]

theorem tail_ok {s : State} (hs : At W base s) {Q : Nat → State → Prop} (H : ∀ h < 2, WP isa (.block tailV) (hview base W h s) (Q h)) :
    WP isa (.block tailZ) s fun t => At W base t ∧ Fr W base s t ∧ ∀ h < 2, Q h (hview base W h t) := by
  obtain ⟨t1, ht1⟩ : ∃ t1, t1 = s.setReg .r11 (s.gpr .r11 + BitVec.ofInt 64 32) := ⟨_, rfl⟩
  have a1 : At W base t1 := by
    subst ht1; exact hs.setReg (by decide) (fun _ => by
      rw [BitVec.toNat_add]; have := hs.ptr .r11 rfl; simp only [BitVec.toNat_ofInt]; omega) (fun h => by cases h)
  have f1 : Fr W base s t1 := by subst ht1; exact .setReg _ (by decide) _
  have e1 : exec (.lea .r11 { base := .r11, disp := 32 }) s = some t1 := by rw [ht1]; rfl
  generalize hc : t1.gpr .rcx = c
  generalize hr : c - (1 : BitVec 32).signExtend 64 = r
  obtain ⟨t, ht⟩ : ∃ t, t = (arithFlags t1 r (c.toNat < ((1 : BitVec 32).signExtend 64).toNat)
      (subOverflow c ((1 : BitVec 32).signExtend 64) r)).setReg .rcx r := ⟨_, rfl⟩
  have e2 : exec (.alu .sub .rcx (.imm 1)) t1 = some t := by rw [ht, ← hr, ← hc]; rfl
  have a2 : At W base t := by
    subst ht; exact (show At W base (arithFlags t1 _ _ _) from ⟨⟨a1.scr.rdi, a1.scr.wr, a1.scr.nowrap⟩, a1.ptr, a1.sym, a1.rax⟩).setReg
      (by decide) (fun h => by cases h) (fun h => by cases h)
  have f2 : Fr W base t1 t := by
    subst ht; exact (show Fr W base t1 (arithFlags t1 _ _ _) from ⟨⟨fun _ _ => rfl, rfl, rfl⟩, Unch.refl _ _ _⟩).trans (.setReg _ (by decide) _)
  refine WP.block_cons_iff.2 ⟨t1, e1, WP.block_cons_iff.2 ⟨t, e2, WP.block_nil ⟨a2, f1.trans f2, fun h hh => ?_⟩⟩⟩
  obtain ⟨u, eu, w⟩ := WP.block_cons_iff.1 (H h hh)
  obtain ⟨u2, eu2, w2⟩ := WP.block_cons_iff.1 w
  have q := WP.block_nil_iff.1 w2
  have hu : u = (arithFlags (hview base W h s) (base + s.gpr .r11 + (32 : BitVec 32).signExtend 64) (2 ^ 64 ≤ (base + s.gpr .r11).toNat + ((32 : BitVec 32).signExtend 64).toNat)
      (addOverflow (base + s.gpr .r11) ((32 : BitVec 32).signExtend 64) (base + s.gpr .r11 + (32 : BitVec 32).signExtend 64))).setReg .r11
        (base + s.gpr .r11 + (32 : BitVec 32).signExtend 64) := by
    rw [← Option.some.injEq]; exact eu.symm
  have hcu : u.gpr .rcx = c := by rw [hu, ← hc, ht1]; rfl
  have hu2 : u2 = (arithFlags u r (c.toNat < ((1 : BitVec 32).signExtend 64).toNat) (subOverflow c ((1 : BitVec 32).signExtend 64) r)).setReg .rcx r := by
    rw [← Option.some.injEq, ← eu2, ← hr, ← hcu]; rfl
  suffices e : hview base W h t = u2 by rw [e]; exact q
  rw [hu2, hu, ht, ht1]
  simp only [arithFlags, State.setFlags, hview, State.setReg, State.mk.injEq]
  refine ⟨funext fun q => ?_, ?_⟩
  · cases q <;> simp [isPtr, BitVec.add_assoc]
  · repeat (first | exact rfl | exact trivial | refine ⟨rfl, ?_⟩ | refine ⟨trivial, ?_⟩)

end

/-! ## Code -/

/-- The instruction on `zmm` registers for a half's instruction, if it has one. -/
def wide1 : Instr → Option Instr
  | .eop o => (wideO o).map .e5op
  | .evLoad d m => if okM m then some (.e5Load d (wideM m)) else none
  | .evStore m r => if okM m then some (.e5Store (wideM m) r) else none
  | .kAddSub sub d k a b => if symK k then some (.ekop (.bin (if sub then .vpsubq else .vpaddq) a b) d k false) else none
  | .lea p m => if isPtr p && m == at_ .rdi m.disp.toNat && decide (0 ≤ m.disp) && decide (m.disp.toNat % 32 = 0) &&
      decide (m.disp.toNat < 2 ^ 31) then some (.mov32 p (.imm (BitVec.ofNat 32 m.disp.toNat))) else none
  | .mov32 .rax (.imm v) => if v.toNat < 16 then some (.mov32 .rax (.imm (BitVec.ofNat 32 (17 * v.toNat)))) else none
  | .mov32 .rcx (.imm v) => some (.mov32 .rcx (.imm v))
  | .kmovwK k .rax => if symK k then some (.kmovwK k .rax) else none
  | _ => none

/-- The code on `zmm` registers for a half's code. -/
def wideL : List Instr → Option (List Instr)
  | [] => some []
  | .alu .add .r11 (.imm 32) :: .alu .sub .rcx (.imm 1) :: r => (wideL r).map (tailZ ++ ·)
  | i :: r => (wide1 i).bind fun i' => (wideL r).map (i' :: ·)

section
variable {base : Addr} {W : Nat}

theorem wide1_ok (hW : 2 * W ≤ 2 ^ 64) (hW32 : W % 32 = 0) {i i' : Instr} (e : wide1 i = some i') {s : State} (hs : At W base s)
    {n : State} (e0 : exec i (hview base W 0 s) = some n) :
    ∃ t, exec i' s = some t ∧ At W base t ∧ Fr W base s t ∧ ∀ h < 2, exec i (hview base W h s) = some (hview base W h t) := by
  cases i with
  | eop o =>
    obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 e
    exact eop_ok h1 hs
  | evLoad d m =>
    simp only [wide1] at e; split at e
    · cases e; exact load_ok hW ‹_› hs e0
    · cases e
  | evStore m r =>
    simp only [wide1] at e; split at e
    · cases e; exact store_ok hW hW32 ‹_› hs e0
    · cases e
  | kAddSub sub d k a b =>
    simp only [wide1] at e; split at e
    · cases e; exact kadd_ok ‹_› hs
    · cases e
  | lea p m =>
    simp only [wide1] at e; split at e
    · rename_i hc
      cases e
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨hp, hm⟩, h0⟩, h32⟩, h31⟩ := hc
      rw [hm]
      rw [hm] at h32 h31
      exact lea_ok hp h32 h31 hs
    · cases e
  | mov32 r src =>
    cases r <;> cases src <;> simp only [wide1, reduceCtorEq] at e
    · split at e
      · cases e; have := rax_ok (W := W) (base := base) ‹_› hs; rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
      · cases e
    · cases e; exact rcx_ok _ hs
  | kmovwK k r =>
    cases r <;> simp only [wide1, reduceCtorEq] at e
    split at e
    · cases e; exact kmov_ok ‹_› hs
    · cases e
  | _ => simp only [wide1, reduceCtorEq] at e

end

section
variable {base : Addr} {W : Nat}

theorem wideL_ok (hW : 2 * W ≤ 2 ^ 64) (hW32 : W % 32 = 0) (l : List Instr) : ∀ {l' : List Instr}, wideL l = some l' →
    ∀ {s : State}, At W base s → ∀ {Q : Nat → State → Prop}, (∀ h < 2, WP isa (.block l) (hview base W h s) (Q h)) →
      WP isa (.block l') s fun t => At W base t ∧ Fr W base s t ∧ ∀ h < 2, Q h (hview base W h t) := by
  induction l using wideL.induct with
  | case1 =>
    intro l' e s hs Q H
    cases e
    exact WP.block_nil ⟨hs, .refl s, fun h hh => WP.block_nil_iff.1 (H h hh)⟩
  | case2 r ih =>
    intro l' e s hs Q H
    simp only [wideL] at e
    obtain ⟨r', h1, rfl⟩ := Option.map_eq_some_iff.1 e
    refine WP.block_append_iff.2 (WP.mono (tail_ok hs (Q := fun h u => WP isa (.block r) u (Q h)) fun h hh => ?_) fun t ⟨at_, f, q⟩ =>
      WP.mono (ih h1 at_ q) fun u ⟨au, fu, qu⟩ => ⟨au, f.trans fu, qu⟩)
    exact WP.block_append_iff.1 (H h hh)
  | case3 i r hne ih =>
    intro l' e s hs Q H
    have e' : wideL (i :: r) = (wide1 i).bind fun i' => (wideL r).map (i' :: ·) := by
      rw [wideL.eq_def]; split
      · rename_i heq; cases heq
      · rename_i r1 heq; simp only [List.cons.injEq] at heq; exact absurd heq.2 (hne r1 heq.1)
      · rename_i heq; simp only [List.cons.injEq] at heq; rw [heq.1, heq.2]
    rw [e'] at e
    obtain ⟨i', h1, h2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨r', h3, rfl⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨n, en, _⟩ := WP.block_cons_iff.1 (H 0 (by decide))
    obtain ⟨t, et, at_, ft, vt⟩ := wide1_ok hW hW32 h1 hs en
    refine WP.block_cons_iff.2 ⟨t, et, WP.mono (ih h3 at_ fun h hh => ?_) fun u ⟨au, fu, qu⟩ => ⟨au, ft.trans fu, qu⟩⟩
    obtain ⟨n', e2, w⟩ := WP.block_cons_iff.1 (H h hh)
    have e3 : some n' = some (hview base W h t) := e2.symm.trans (vt h hh)
    cases e3
    exact w

end

/-! ## Programs -/

def wideP : Prog isa → Option (Prog isa)
  | .block l => (wideL l).map .block
  | .seq a b => (wideP a).bind fun a' => (wideP b).map (.seq a')
  | .loop b c => (wideP b).map (.loop · c)
  | _ => none

theorem eval_hview {base : Addr} {W h : Nat} (c : Cond) (t : State) : isa.eval c (hview base W h t) = isa.eval c t := by
  cases c <;> rfl

theorem loop_inv {b : Prog isa} {c : Cond} {v v' : State} {tr : List Leak} (ex : Exec isa (.loop b c) v tr v') :
    (∃ t0, Exec isa b v t0 v' ∧ isa.eval c v' = some false) ∨
      (∃ t0 s' t', Exec isa b v t0 s' ∧ isa.eval c s' = some true ∧ Exec isa (.loop b c) s' t' v' ∧ t'.length < tr.length) := by
  cases ex with
  | loopExit a hc => exact .inl ⟨_, a, hc⟩
  | loopNext a hc b2 => exact .inr ⟨_, _, _, a, hc, b2, by simp only [List.length_append, List.length_cons]; omega⟩

theorem loop_fold {b : Prog isa} {c : Cond} {s : State} {P : State → Prop}
    (h : WP isa b s fun t => (isa.eval c t = some false ∧ P t) ∨ (isa.eval c t = some true ∧ WP isa (.loop b c) t P)) :
    WP isa (.loop b c) s P := by
  obtain ⟨t0, s', e1, h2⟩ := h
  rcases h2 with ⟨hc, hp⟩ | ⟨hc, t', s'', e2, hp⟩
  · exact ⟨_, _, .loopExit e1 hc, hp⟩
  · exact ⟨_, _, .loopNext e1 hc e2, hp⟩

theorem loop_unfold {b : Prog isa} {c : Cond} {v : State} {Q : State → Prop} (h : WP isa (.loop b c) v Q) :
    WP isa b v fun v' => (isa.eval c v' = some false ∧ Q v') ∨ (isa.eval c v' = some true ∧ WP isa (.loop b c) v' Q) := by
  obtain ⟨tr, v', ex, q⟩ := h
  rcases loop_inv ex with ⟨t0, e1, hc⟩ | ⟨t0, s', t', e1, hc, e2, _⟩
  · exact ⟨t0, v', e1, .inl ⟨hc, q⟩⟩
  · exact ⟨t0, s', e1, .inr ⟨hc, t', v', e2, q⟩⟩

section
variable {base : Addr} {W : Nat}

/-- `Z` does in each half what `V` does. -/
def Sim (W : Nat) (base : Addr) (Z V : Prog isa) : Prop :=
  ∀ {s : State}, At W base s → ∀ {Q : Nat → State → Prop}, (∀ h < 2, WP isa V (hview base W h s) (Q h)) →
    WP isa Z s fun t => At W base t ∧ Fr W base s t ∧ ∀ h < 2, Q h (hview base W h t)

theorem Sim.seq {Z Z' V V' : Prog isa} (a : Sim W base Z V) (b : Sim W base Z' V') : Sim W base (.seq Z Z') (.seq V V') := fun hs Q H =>
  WP.seq (WP.mono (a hs (Q := fun h t => WP isa V' t (Q h)) fun h hh => WP.seq_iff.1 (H h hh)) fun _ ⟨at_, f, q⟩ =>
    WP.mono (b at_ q) fun _ ⟨a', f', q'⟩ => ⟨a', f.trans f', q'⟩)

theorem Sim.loop {Z V : Prog isa} (a : Sim W base Z V) (c : Cond) : Sim W base (.loop Z c) (.loop V c) := by
  suffices key : ∀ N {s : State}, At W base s → ∀ {Q : Nat → State → Prop},
      (∃ tr v', Exec isa (.loop V c) (hview base W 0 s) tr v' ∧ Q 0 v' ∧ tr.length ≤ N) →
      (∀ h < 2, WP isa (.loop V c) (hview base W h s) (Q h)) →
      WP isa (.loop Z c) s fun t => At W base t ∧ Fr W base s t ∧ ∀ h < 2, Q h (hview base W h t) by
    intro s hs Q H
    obtain ⟨tr, v', ex, q⟩ := H 0 (by decide)
    exact key tr.length hs ⟨tr, v', ex, q, Nat.le_refl _⟩ H
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
  intro s hs Q ⟨tr, v', ex, q, hN⟩ H
  -- what each half does after one pass of the body
  let Q' : Nat → State → Prop := fun h u => if h = 0 then
      (isa.eval c u = some false ∧ Q 0 u) ∨
        (isa.eval c u = some true ∧ ∃ tr' v'', Exec isa (.loop V c) u tr' v'' ∧ Q 0 v'' ∧ tr'.length < N)
    else (isa.eval c u = some false ∧ Q h u) ∨ (isa.eval c u = some true ∧ WP isa (.loop V c) u (Q h))
  have H' : ∀ h < 2, WP isa V (hview base W h s) (fun u => Q' h u ∧ ((isa.eval c u = some false ∧ Q h u) ∨
      (isa.eval c u = some true ∧ WP isa (.loop V c) u (Q h)))) := by
    intro h hh
    refine WP.and ?_ (loop_unfold (H h hh))
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · rcases loop_inv ex with ⟨t0, e1, hc⟩ | ⟨t0, s', t', e1, hc, e2, hl⟩
      · exact ⟨t0, v', e1, by simp only [Q', ↓reduceIte]; exact .inl ⟨hc, q⟩⟩
      · exact ⟨t0, s', e1, by simp only [Q', ↓reduceIte]; exact .inr ⟨hc, t', v', e2, q, by omega⟩⟩
    · exact WP.mono (loop_unfold (H 1 (by decide))) fun u hu => by simp only [Q', Nat.one_ne_zero, ↓reduceIte]; exact hu
  refine loop_fold (WP.mono (a hs H') fun t ⟨at_, f, hq⟩ => ?_)
  have ev : ∀ h, isa.eval c (hview base W h t) = isa.eval c t := fun h => eval_hview c t
  obtain ⟨q0, _⟩ := hq 0 (by decide)
  simp only [Q', ↓reduceIte] at q0
  rcases q0 with ⟨hc, _⟩ | ⟨hc, tr', v'', ex', q'', hl⟩
  · have ec := (ev 0).symm.trans hc
    refine .inl ⟨ec, at_, f, fun h hh => ?_⟩
    obtain ⟨_, hh'⟩ := hq h hh
    rcases hh' with ⟨_, qq⟩ | ⟨hc', _⟩
    · exact qq
    · cases ec.symm.trans ((ev h).symm.trans hc')
  · have ec := (ev 0).symm.trans hc
    refine .inr ⟨ec, WP.mono (ih tr'.length (by omega) at_ ⟨tr', v'', ex', q'', Nat.le_refl _⟩ fun h hh => ?_)
      fun u ⟨au, fu, qu⟩ => ⟨au, f.trans fu, qu⟩⟩
    obtain ⟨_, hh'⟩ := hq h hh
    rcases hh' with ⟨hc', _⟩ | ⟨_, w⟩
    · cases ec.symm.trans ((ev h).symm.trans hc')
    · exact w

theorem wideP_ok (hW : 2 * W ≤ 2 ^ 64) (hW32 : W % 32 = 0) : ∀ (V : Prog isa) {Z : Prog isa}, wideP V = some Z → Sim W base Z V
  | .block l, Z, e => by
    obtain ⟨l', h1, rfl⟩ := Option.map_eq_some_iff.1 e
    intro hs Q H
    exact wideL_ok hW hW32 l h1 hs H
  | .seq a b, Z, e => by
    obtain ⟨a', h1, h2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨b', h3, rfl⟩ := Option.map_eq_some_iff.1 h2
    exact Sim.seq (wideP_ok hW hW32 a h1) (wideP_ok hW hW32 b h3)
  | .loop b c, Z, e => by
    obtain ⟨b', h1, rfl⟩ := Option.map_eq_some_iff.1 e
    exact Sim.loop (wideP_ok hW hW32 b h1) c
  | .ite .., _, e | .call .., _, e | .frame .., _, e | .icall .., _, e => by simp only [wideP, reduceCtorEq] at e

/-- As `wideP`, also through calls: each function called is the 512-bit one of the 256-bit one's, named by `nm`. -/
def wideC (nm : String → String) : Prog isa → Option (Prog isa)
  | .block l => (wideL l).map .block
  | .seq a b => (wideC nm a).bind fun a' => (wideC nm b).map (.seq a')
  | .loop b c => (wideC nm b).map (.loop · c)
  | .call n b => (wideC nm b).map (.call (nm n))
  | _ => none

/-- Inlined, it is `wideP`'s of the inlined code. -/
theorem wideC_inline (nm : String → String) : ∀ (V : Prog isa) {Z : Prog isa}, wideC nm V = some Z →
    wideP V.inlineAll = some Z.inlineAll
  | .block l, Z, e => by
    obtain ⟨l', h1, rfl⟩ := Option.map_eq_some_iff.1 e
    simp only [Code.inlineAll, wideP, h1, Option.map_some]
  | .seq a b, Z, e => by
    obtain ⟨a', h1, h2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨b', h3, rfl⟩ := Option.map_eq_some_iff.1 h2
    simp only [Code.inlineAll, wideP, wideC_inline nm a h1, wideC_inline nm b h3, Option.bind_some, Option.map_some]
  | .loop b c, Z, e => by
    obtain ⟨b', h1, rfl⟩ := Option.map_eq_some_iff.1 e
    simp only [Code.inlineAll, wideP, wideC_inline nm b h1, Option.map_some]
  | .call n b, Z, e => by
    obtain ⟨b', h1, rfl⟩ := Option.map_eq_some_iff.1 e
    simp only [Code.inlineAll]
    exact wideC_inline nm b h1
  | .ite .., _, e | .frame .., _, e | .icall .., _, e => by simp only [wideC, reduceCtorEq] at e

theorem wideC_ok (hW : 2 * W ≤ 2 ^ 64) (hW32 : W % 32 = 0) (nm : String → String) {V Z : Prog isa}
    (e : wideC nm V = some Z) : Sim W base Z.inlineAll V.inlineAll :=
  wideP_ok hW hW32 _ (wideC_inline nm V e)

end

end VG.Proof.Fe48.X86_64.Halves
