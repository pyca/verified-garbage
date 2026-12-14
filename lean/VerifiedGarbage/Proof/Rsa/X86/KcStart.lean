module

public import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Rsa.X86.KeyRt.Scalar
import VerifiedGarbage.Proof.Bignum.X86.ArgumentFrame
import VerifiedGarbage.Proof.Rsa.X86.InvParts
import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Rsa.X86.WordRt.Guard
public import VerifiedGarbage.Proof.Rsa.X86.WordRt.Loop
import VerifiedGarbage.Proof.Rsa.X86.WordRt.Mul
import VerifiedGarbage.Proof.Rsa.X86.WordRt.Eq
import VerifiedGarbage.Proof.Mont.X86.Instr
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86.Wp
public import VerifiedGarbage.Proof.Rsa.X86.KeyRt.MulMod
import VerifiedGarbage.Proof.Rsa.X86.KeyRt.Zero
import VerifiedGarbage.Proof.Framework.PlainSimp
public import VerifiedGarbage.TCB.X86.Isa
public import VerifiedGarbage.Proof.Rsa.X86.KeyArrs
public import VerifiedGarbage.Impl.Rsa.X86.KeyCheck
public import VerifiedGarbage.Impl.Rsa.X86.KeyCheckRt
public import VerifiedGarbage.Proof.Rsa.X86.KeyRt.Base
public import Aesop.BuiltinRules
import VerifiedGarbage.Proof.Framework.InstancePriority
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Mont.Words32
import VerifiedGarbage.Proof.Mont.X86.Words
import VerifiedGarbage.TCB.X86.State
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Framework.X86.CallBody

/-! ### `Rsa.X86.KcWord`, which this module and modules that import it used -/

section

/-! ### `Rsa.X86.KcOps`, which this module and modules that import it used -/

section

/-! ### `Rsa.X86.KcBase`, which this module and modules that import it used -/

section

/-! # The checks of an RSA key on i686: the state between the steps

`Geo`: the working space (`B`, `Z` bytes), the modulus's length `len`, of
the width `w = kw len`, which key is checked, and how many calls deep the
steps run (`k`: 0 in the checks, 1 in a function they call), which two runs
share; `Vals`: the numbers read, which they may not. `Stg g s₀ A live c s`:
from the state `s₀` the steps start from, they wrote only the arrays, the
header words they may and the return addresses of their calls, the arrays
`live` hold `A`, and the mask is `c`, with the length and the working space's
arguments (`RtWs`) as they were.
-/

@[expose] public section

namespace VG.Proof.Rsa.X86.KeyCheck
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86
open VG.Impl.Rsa.X86.Keys hiding slot
open VG.Impl.Rsa.X86.KeyCheck
open VG.Proof.Rsa.X86.Keys

structure Geo where
  B : Addr
  Z : Nat
  len : Nat
  full : Bool
  /-- How many calls deep: the arguments lie `k` slots further. -/
  k : Nat

/-- The width in words. -/
abbrev Geo.w (g : Geo) : Nat := VG.Proof.Rsa.X86.KeyRt.kw g.len

/-- Where the operations find the length and the working space. -/
abbrev Geo.L (g : Geo) : VG.Impl.Rsa.X86.KeyRt.Lay := VG.Impl.Rsa.X86.KeyCheckRt.lay g.full g.k

/-- One call deeper. -/
abbrev Geo.inner (g : Geo) : Geo := { g with k := g.k + 1 }

structure Vals where
  n : Nat
  e : Nat
  p : Nat
  q : Nat
  dP : Nat
  dQ : Nat
  qI : Nat
  d : Nat

/-- The arrays after the numbers are read (in the order the entry reads them). -/
def vals (v : Vals) : Nat → Nat :=
  upd (upd (upd (upd (upd (upd (upd (upd (fun _ => 0) aE v.e) aD v.d) aP v.p) aQ v.q) aDP v.dP) aDQ v.dQ)
    aQI v.qI) aN v.n

/-- The header words the checks write. -/
abbrev bodySlots : List Nat := [sB, sC, sT, sF, sMask, VG.Impl.Rsa.X86.KeyRt.sCy, VG.Impl.Rsa.X86.KeyRt.sQb,
  VG.Impl.Rsa.X86.WordModRt.oD, VG.Impl.Rsa.X86.WordModRt.oV, VG.Impl.Bignum.X86.R2Words.oMask VG.Impl.Rsa.X86.WordModRt.h0,
  VG.Impl.Rsa.X86.WordModRt.oSteps, VG.Impl.Rsa.X86.WordModRt.oQ, VG.Impl.Rsa.X86.WordModRt.oU0,
  VG.Impl.Rsa.X86.WordModRt.oU2, VG.Impl.Rsa.X86.WordModRt.oD1, VG.Impl.Rsa.X86.WordModRt.oDig,
  VG.Impl.Rsa.X86.WordModRt.oJ, VG.Impl.Rsa.X86.KeyCheckRt.sG]

theorem bodySlots_hdr : ∀ d ∈ bodySlots, d + 4 ≤ hdr := by decide

/-- The workspace base and stack pointer are preserved. -/
abbrev bodyRegs : List Reg := [.eax, .ecx, .edx, .ebp, .ebx, .esi]

/-- The return addresses of the calls under way below the stack pointer `sp` the steps start
from: two deep in the checks (`k = 0`), whose calls call, one in a function they call. -/
def rets (B : Addr) (sp : BitVec 32) (k : Nat) : List (Nat × Nat) :=
  retR B sp :: if k = 0 then [retR B (sp - 4)] else []

/-- `m'` is `m` but on the arrays `js`, the header words `ds` and the return addresses `rets`. -/
def KeepS (B : Addr) (w : Nat) (js ds : List Nat) (sp : BitVec 32) (k : Nat) (m m' : Mem) : Prop :=
  VG.Proof.Mont.Outs B (ranges w js ds ++ rets B sp k) m m'

theorem KeepS.trans {B : Addr} {w : Nat} {js ds : List Nat} {sp : BitVec 32} {k : Nat} {m₁ m₂ m₃ : Mem}
    (h₁ : KeepS B w js ds sp k m₁ m₂) (h₂ : KeepS B w js ds sp k m₂ m₃) : KeepS B w js ds sp k m₁ m₃ :=
  VG.Proof.Mont.Outs.trans h₁ h₂

theorem KeepS.refl (B : Addr) (w : Nat) (js ds : List Nat) (sp : BitVec 32) (k : Nat) (m : Mem) :
    KeepS B w js ds sp k m m :=
  VG.Proof.Mont.Outs.refl _ _ _

/-- A frame with the return address of a call from `sp`, as `KeepS`. -/
theorem _root_.VG.Proof.Rsa.X86.Keys.KeepR.keepS {B : Addr} {w : Nat} {js ds js' ds' : List Nat} {sp : BitVec 32} {m m' : Mem}
    (h : KeepR B w js ds sp m m') (k : Nat) (hj : ∀ j ∈ js, j ∈ js') (hd : ∀ d ∈ ds, d ∈ ds') :
    KeepS B w js' ds' sp k m m' := by
  refine VG.Proof.Mont.Outs.mono (h.mono hj hd) fun r hr => ?_
  rcases List.mem_append.mp hr with hr | hr
  · exact List.mem_append_left _ hr
  · rw [List.mem_singleton.mp hr]; exact List.mem_append_right _ List.mem_cons_self

/-- The frame of a function the checks call from `sp`, as the checks'. -/
theorem KeepS.ofInner {B : Addr} {w k : Nat} {js ds js' ds' : List Nat} {sp : BitVec 32} {m m' : Mem}
    (h : KeepS B w js ds (sp - 4) (k + 1) m m') (hj : ∀ j ∈ js, j ∈ js') (hd : ∀ d ∈ ds, d ∈ ds') :
    KeepS B w js' ds' sp 0 m m' := by
  refine VG.Proof.Mont.Outs.mono h fun r hr => ?_
  rcases List.mem_append.mp hr with hr | hr
  · refine List.mem_append_left _ ?_
    simp only [ranges, List.mem_append, List.mem_map] at hr ⊢
    rcases hr with ⟨j, hj', rfl⟩ | ⟨d, hd', rfl⟩
    · exact .inl ⟨j, hj j hj', rfl⟩
    · exact .inr ⟨d, hd d hd', rfl⟩
  · simp only [rets, Nat.add_one_ne_zero, ite_false, List.mem_singleton] at hr
    rw [hr]; exact List.mem_append_right _ (by simp [rets])

/-- The word below the return address below `esp` lies past the working space's end (modulo 2⁶⁴). -/
theorem Scr.ret_far4 {s : State} {Z : Nat} {B : Addr} (h : Scr s B Z) : RetFar B (s.gpr .esp - 4) Z := by
  obtain ⟨sp20, apart⟩ := h.stk
  have nw := h.nowrap
  have esp := (s.gpr .esp).isLt
  have ea : ((s.gpr .esp - 4 - 4).setWidth 64).toNat = (s.gpr .esp).toNat - 8 := by bv_omega
  simp only [RetFar, ofs, BitVec.toNat_sub, ea]
  have hB := B.isLt
  omega

/-- The 8 bytes below `esp` lie apart from the working space. -/
theorem Scr.room8 {s : State} {B : Addr} {Z : Nat} (h : Scr s B Z) :
    8 ≤ (s.gpr .esp).toNat ∧
      Region.Disjoint ⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 8, 8⟩ ⟨B, Z⟩ := by
  obtain ⟨sp20, apart⟩ := h.stk
  have nw := h.nowrap
  have esp := (s.gpr .esp).isLt
  refine ⟨by omega, fun x h₁ h₂ => ?_⟩
  have ea : ((s.gpr .esp).setWidth 64 - BitVec.ofNat 64 8).toNat = (s.gpr .esp).toNat - 8 := by bv_omega
  simp only [Region.Contains, BitVec.toNat_sub, ea] at h₁ h₂
  have hx := x.isLt
  have hB := B.isLt
  omega

/-- A stack argument lies apart from the word below the return address below `esp`. -/
theorem stackArg_ret4 {s : State} {i : Nat} (sp8 : 8 ≤ (s.gpr .esp).toNat)
    (top : (s.gpr .esp).toNat + 4 + 4 * i + 4 ≤ 2 ^ 32) :
    Region.Disjoint ⟨VG.Proof.Dsa.X86.stackAddress s i, 4⟩ ⟨(s.gpr .esp - 4 - 4).setWidth 64, 4⟩ := by
  have ea : ((s.gpr .esp - 4 - 4).setWidth 64).toNat = (s.gpr .esp).toNat - 8 := by bv_omega
  have eb : (VG.Proof.Dsa.X86.stackAddress s i).toNat = (s.gpr .esp).toNat + (4 + 4 * i) := by
    simp only [VG.Proof.Dsa.X86.stackAddress, VG.X86.addr]
    bv_omega
  exact Region.disjoint_of_le (r₁ := ⟨(s.gpr .esp - 4 - 4).setWidth 64, 4⟩)
    (r₂ := ⟨VG.Proof.Dsa.X86.stackAddress s i, 4⟩) (.inl (by dsimp only; rw [ea, eb]; omega))
    (by dsimp only; rw [ea]; omega) (by dsimp only; rw [eb]; omega) |>.symm

/-- `KeepS`'s frame as regions: the working space and the 8 bytes below `sp`. -/
theorem KeepS.frame {B : Addr} {w k Z : Nat} {js ds : List Nat} {sp : BitVec 32} {m m' : Mem}
    (h : KeepS B w js ds sp k m m') (far : RetFar B sp Z) (far' : RetFar B (sp - 4) Z)
    (hj : ∀ j ∈ js, arr w j + S w ≤ Z) (hd : ∀ d ∈ ds, d + 4 ≤ Z) :
    Frame [⟨B, Z⟩, ⟨(sp - 4).setWidth 64, 4⟩, ⟨(sp - 4 - 4).setWidth 64, 4⟩] m m' := by
  intro x hx
  have h1 := hx _ List.mem_cons_self
  have h2 := hx _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have h3 := hx _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [Region.Contains] at h1 h2 h3
  refine h x fun r hr => ?_
  rcases List.mem_append.mp hr with hr | hr
  · simp only [ranges, List.mem_append, List.mem_map] at hr
    rcases hr with ⟨j, hj', rfl⟩ | ⟨d, hd', rfl⟩
    · have := hj j hj'; dsimp only; simp only [ofs]; omega
    · have := hd d hd'; dsimp only; simp only [ofs]; omega
  · have hr' : r = retR B sp ∨ r = retR B (sp - 4) := by
      simp only [rets, List.mem_cons] at hr
      rcases hr with e | hr
      · exact .inl e
      · split at hr
        · exact .inr (List.mem_singleton.mp hr)
        · cases hr
    have hx' := x.isLt
    have hB := B.isLt
    rcases hr' with rfl | rfl
    · obtain ⟨f1, f2⟩ := far
      simp only [ofs, BitVec.toNat_sub] at f1 f2 h2 ⊢
      have ha := ((sp - 4).setWidth 64).isLt
      omega
    · obtain ⟨f1, f2⟩ := far'
      simp only [ofs, BitVec.toNat_sub] at f1 f2 h3 ⊢
      have ha := ((sp - 4 - 4).setWidth 64).isLt
      omega

/-- Between the steps. -/
structure Stg (g : Geo) (s0 : State) (A : Nat → Nat) (live : List Nat) (c : Bool) (s : State) : Prop where
  ws : VG.Proof.Rsa.X86.KeyRt.RtWs g.L s g.B g.Z g.len nArr
  keep : KeepS g.B g.w (List.range nArr) bodySlots (s0.gpr .esp) g.k s0.mem s.mem
  rest : Keeps bodyRegs s0 s
  arrs : Arrs s.mem g.B g.w A live
  live_lt : ∀ j ∈ live, j < nArr
  vdTop : w32 s.mem g.B (arr g.w aVD + 4 * g.w) = 0
  mask : slot s.mem g.B sMask = if c then 1 else 0
  tp : VG.Proof.Rsa.X86.KeyRt.RtTop g.L s0
  /-- The stack the calls still to come use, apart from the working space. -/
  room : StkOkD (24 - 4 * g.k) (s0.gpr .esp) g.B g.Z

theorem Stg.esp {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) : s.gpr .esp = s0.gpr .esp := h.rest.1 _ (by decide)

/-- The stack arguments above a call's return address. -/
theorem Stg.top {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) : VG.Proof.Rsa.X86.KeyRt.RtTop g.L s := h.tp.of_esp h.esp

/-- A step from `Stg`. -/
theorem Stg.next {g : Geo} {s0 s t : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) {js ds : List Nat} {rs : List Reg}
    (hw : VG.Proof.Rsa.X86.KeyRt.RtWs g.L t g.B g.Z g.len nArr)
    (k : Keep g.B g.w js ds s.mem t.mem) (hjs : ∀ j ∈ js, j < nArr) (hds : ∀ d ∈ ds, d ∈ bodySlots)
    (r : Keeps rs s t) (hrs : ∀ x ∈ rs, x ∈ bodyRegs) {A' : Nat → Nat} {live' : List Nat} {c' : Bool}
    (ha : Arrs t.mem g.B g.w A' live') (hl : ∀ j ∈ live', j < nArr)
    (vd : w32 t.mem g.B (arr g.w aVD + 4 * g.w) = 0)
    (mk : slot t.mem g.B sMask = if c' then 1 else 0) : Stg g s0 A' live' c' t := by
  exact ⟨hw, h.keep.trans (k.keepR.keepS g.k (fun j hj => List.mem_range.2 (hjs j hj)) hds),
    h.rest.trans (r.mono hrs), ha, hl, vd, mk, h.tp, h.room⟩

/-- A step from `Stg` that may also write a call's return address. -/
theorem Stg.nextR {g : Geo} {s0 s t : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) {js ds : List Nat} {rs : List Reg}
    (hw : VG.Proof.Rsa.X86.KeyRt.RtWs g.L t g.B g.Z g.len nArr)
    (k : KeepR g.B g.w js ds (s.gpr .esp) s.mem t.mem) (hjs : ∀ j ∈ js, j < nArr) (hds : ∀ d ∈ ds, d ∈ bodySlots)
    (r : Keeps rs s t) (hrs : ∀ x ∈ rs, x ∈ bodyRegs) {A' : Nat → Nat} {live' : List Nat} {c' : Bool}
    (ha : Arrs t.mem g.B g.w A' live') (hl : ∀ j ∈ live', j < nArr)
    (vd : w32 t.mem g.B (arr g.w aVD + 4 * g.w) = 0)
    (mk : slot t.mem g.B sMask = if c' then 1 else 0) : Stg g s0 A' live' c' t :=
  ⟨hw, h.keep.trans ((k.sp h.esp).keepS g.k (fun j hj => List.mem_range.2 (hjs j hj)) hds),
    h.rest.trans (r.mono hrs), ha, hl, vd, mk, h.tp, h.room⟩

/-- The mask through a step that leaves its slot. -/
theorem Stg.mask_keep {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) {js ds : List Nat} {m' : Mem} (k : Keep g.B g.w js ds s.mem m')
    (hd : ∀ d ∈ ds, sMask + 4 ≤ d ∨ d + 4 ≤ sMask) : slot m' g.B sMask = if c then 1 else 0 := by
  rw [k.slot (by decide) hd, h.mask]

/-- `Stg.mask_keep`, through a call's return address. -/
theorem Stg.mask_keepR {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) {js ds : List Nat} {m' : Mem} (k : KeepR g.B g.w js ds (s.gpr .esp) s.mem m')
    (hd : ∀ d ∈ ds, sMask + 4 ≤ d ∨ d + 4 ≤ sMask) : slot m' g.B sMask = if c then 1 else 0 := by
  rw [k.slotW h.ws (by decide) hd, h.mask]

/-- `Stg.vd_keep`, through a call's return address. -/
theorem Stg.vd_keepR {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) {js ds : List Nat} {m' : Mem} (k : KeepR g.B g.w js ds (s.gpr .esp) s.mem m')
    (hj : ∀ j ∈ js, j ≠ aVD) (hd : ∀ d ∈ ds, d + 4 ≤ hdr) :
    w32 m' g.B (arr g.w aVD + 4 * g.w) = 0 := by
  rw [k.wordW h.ws (i := g.w) (by show 4 * g.w + 4 ≤ S g.w; simp only [S]; omega_using []) hj hd (by decide), h.vdTop]

/-- `Stg.arrs_keep`, through a call's return address. -/
theorem Stg.arrs_keepR {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) {js ds : List Nat} {m' : Mem} (k : KeepR g.B g.w js ds (s.gpr .esp) s.mem m')
    (hj : ∀ j ∈ live, j ∉ js) (hd : ∀ d ∈ ds, d + 4 ≤ hdr) : Arrs m' g.B g.w A live :=
  h.arrs.keepR k h.ws.retFar h.ws.ws (fun j hj' => ⟨h.live_lt j hj', hj j hj'⟩) hd

/-- `Stg.arrs_write`, through a call's return address. -/
theorem Stg.arrs_writeR {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) {js ds : List Nat} {m' : Mem} (k : KeepR g.B g.w js ds (s.gpr .esp) s.mem m')
    {o v : Nat} (e : num m' g.B g.w o = v) (hj : ∀ j ∈ live, j = o ∨ j ∉ js) (hd : ∀ d ∈ ds, d + 4 ≤ hdr) :
    Arrs m' g.B g.w (upd A o v) live :=
  h.arrs.writeR k h.ws.retFar h.ws.ws e (fun j hj' => (hj j hj').imp_right fun n => ⟨h.live_lt j hj', n⟩) hd

/-- The top word of `aVD` through a step that leaves `aVD`. -/
theorem Stg.vd_keep {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) {js ds : List Nat} {m' : Mem} (k : Keep g.B g.w js ds s.mem m')
    (hj : ∀ j ∈ js, j ≠ aVD) (hd : ∀ d ∈ ds, d + 4 ≤ hdr) :
    w32 m' g.B (arr g.w aVD + 4 * g.w) = 0 := by
  rw [k.word (by simp only [S]; omega_using []) hj hd (h.ws.ws.fit64 (by decide)), h.vdTop]

/-- The arrays through a step that writes none of them. -/
theorem Stg.arrs_keep {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) {js ds : List Nat} {m' : Mem} (k : Keep g.B g.w js ds s.mem m')
    (hj : ∀ j ∈ live, j ∉ js) (hd : ∀ d ∈ ds, d + 4 ≤ hdr) : Arrs m' g.B g.w A live :=
  h.arrs.keep k h.ws.ws (fun j hj' => ⟨h.live_lt j hj', hj j hj'⟩) hd

/-- The arrays through a step that writes `o := v`. -/
theorem Stg.arrs_write {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) {js ds : List Nat} {m' : Mem} (k : Keep g.B g.w js ds s.mem m') {o v : Nat}
    (e : num m' g.B g.w o = v) (hj : ∀ j ∈ live, j = o ∨ j ∉ js) (hd : ∀ d ∈ ds, d + 4 ≤ hdr) :
    Arrs m' g.B g.w (upd A o v) live :=
  h.arrs.write k h.ws.ws e (fun j hj' => (hj j hj').imp_right fun n => ⟨h.live_lt j hj', n⟩) hd

/-- The mask and'ed with a check. -/
theorem acc_bits {x y : Nat} {c d : Bool} (hx : x = if c then 1 else 0) (hy : y = if d then 1 else 0) :
    (if x = 1 ∧ y = 1 then 1 else 0) = if (c && d) then 1 else 0 := by
  subst hx hy; cases c <;> cases d <;> rfl

theorem bit_le {c : Bool} {x : Nat} (h : x = if c then 1 else 0) : x ≤ 1 := by
  subst h; cases c <;> decide

end VG.Proof.Rsa.X86.KeyCheck

end

end

/-! # The checks of an RSA key on i686: the steps on `Stg`

`copy`, `clrLow`, the comparisons `ltA` and `eqA` (and'ed into the mask)
each from `Stg` to `Stg`.
-/

@[expose] public section

namespace VG.Proof.Rsa.X86.KeyCheck
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86
open VG.Impl.Rsa.X86.Keys hiding slot
open VG.Impl.Rsa.X86.KeyCheck VG.Impl.Rsa.X86.KeyCheckRt
open VG.Proof.Rsa.X86.Keys
open VG.Proof.Rsa (borrow_iff)
open VG.Proof.Rsa.X86.KeyRt (RtWs MulIdx mulArrs)

theorem opRegs_body : ∀ x ∈ [.eax, .ecx, .edx, .ebp, .ebx], x ∈ bodyRegs := by decide
theorem subRegs_body : ∀ x ∈ [.eax, .ebx, .ecx, .edx, .ebp], x ∈ bodyRegs := by decide
theorem allRegs_body : ∀ x ∈ [.eax, .ecx, .edx, .ebp, .ebx, .esi], x ∈ bodyRegs := by decide

theorem Stg.sub {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) {live' : List Nat} (hs : ∀ j ∈ live', j ∈ live) : Stg g s0 A live' c s :=
  { h with arrs := h.arrs.sub hs, live_lt := fun j hj => h.live_lt j (hs j hj) }

theorem Stg.congr {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) {A' : Nat → Nat} (e : live.map A = live.map A') : Stg g s0 A' live c s :=
  { h with arrs := h.arrs.congr e }

theorem Stg.congr' {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) {A' : Nat → Nat} (e : ∀ j ∈ live, A j = A' j) : Stg g s0 A' live c s :=
  { h with arrs := fun j hj => (h.arrs j hj).trans (e j hj) }

/-- A step from `Stg` that writes no memory and only the registers `rs`. -/
theorem Stg.regs {g : Geo} {s0 s t : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) {rs : List Reg} (K : Keeps rs s t) (mem : t.mem = s.mem)
    (hrs : ∀ x ∈ rs, x ∈ bodyRegs) : Stg g s0 A live c t := by
  have k : Keep g.B g.w [] [] s.mem t.mem := by rw [mem]; exact Keep.refl _ _ _ _ _
  exact h.next (h.ws.keep K (by intro e; have := hrs _ e; simp [bodyRegs] at this)
      (by intro e; have := hrs _ e; simp [bodyRegs] at this) (by rw [mem]; exact fun _ _ => rfl))
    k (by simp) (by simp) K hrs (h.arrs_keep k (by simp) (by simp)) h.live_lt
    (h.vd_keep k (by simp) (by simp)) (h.mask_keep k (by simp))

/-- `copy o a`, `o` then tracked. -/
theorem Stg.copy_ok {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) {k : Nat} (hk : g.k = k) {o a : Nat} (ho : o < nArr) (ha : a ∈ live) (hoa : o ≠ a) :
    WP isa (VG.Impl.Rsa.X86.KeyRt.copy (lay g.full k) o a) s (Stg g s0 (upd A o (A a)) (o :: live) c) := by
  subst hk
  refine WP.mono (VG.Proof.Rsa.X86.KeyRt.copy_ok h.ws ho (h.live_lt a ha) hoa) fun t ⟨ht, k, e, r, top⟩ => ?_
  refine h.next ht k (by simpa using ho) (by simp) r (by decide) ?_ ?_ ?_ (h.mask_keep k (by simp))
  · have e' : num t.mem g.B g.w o = A a := e.trans (h.arrs.get ha)
    exact (h.arrs_write k e' (fun j _ => (Decidable.em (j = o)).imp_right fun n => by simpa using n)
      (by simp)).cons (by rw [upd_self]; exact e')
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact ho
    · exact h.live_lt j hj'
  · by_cases hv : o = aVD
    · subst hv; rw [top, h.vdTop]
    · exact h.vd_keep k (by simpa using hv) (by simp)

/-- `clrLow j`. -/
theorem Stg.clrLow_ok {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) {k : Nat} (hk : g.k = k) {j : Nat} (hj : j ∈ live) :
    WP isa (.block (VG.Impl.Rsa.X86.KeyRt.clrLow (lay g.full k) j)) s (Stg g s0 (upd A j (2 * (A j / 2))) live c) := by
  subst hk
  refine WP.mono (VG.Proof.Rsa.X86.KeyRt.clrLow_ok h.ws (h.live_lt j hj)) fun t ⟨ht, k, e, r, top⟩ => ?_
  refine h.next ht k (by simpa using h.live_lt j hj) (by simp) r (by decide)
    (h.arrs_write k (by rw [e, h.arrs.get hj]) (fun i _ => (Decidable.em (i = j)).imp_right fun n => by
      simpa using n) (by simp)) h.live_lt ?_ (h.mask_keep k (by simp))
  by_cases hv : j = aVD
  · subst hv; rw [top, h.vdTop]
  · exact h.vd_keep k (by simpa using hv) (by simp)

/-- The check in `sF` and'ed into the mask. -/
theorem Stg.acc_ok {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c d : Bool}
    (h : Stg g s0 A live c s) (hf : slot s.mem g.B sF = if d then 1 else 0) :
    WP isa (.block acc) s (Stg g s0 A live (c && d)) := by
  unfold acc
  refine WP.mono (VG.Proof.Rsa.X86.KeyRt.andS_ok h.ws (by decide) (by decide) (by decide) (bit_le h.mask) (bit_le hf))
    fun t ⟨ht, k, e, r⟩ => ?_
  refine h.next ht k (by simp) (by decide) r (by decide) (h.arrs_keep k (by simp) (by decide)) h.live_lt
    (h.vd_keep k (by simp) (by decide)) ?_
  rw [e, acc_bits h.mask hf]

/-- `ltA a b`: the mask and'ed with `[a] < [b]`. -/
theorem Stg.ltA_ok {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) {k : Nat} (hk : g.k = k) {a b : Nat} (ha : a ∈ live) (hb : b ∈ live) (hW : aW ∉ live) :
    WP isa (seqs (ltA g.full a b k)) s (Stg g s0 A live (c && decide (A a < A b))) := by
  subst hk
  have na := h.live_lt a ha
  have nb := h.live_lt b hb
  have hWa : aW ≠ a := fun e => hW (e ▸ ha)
  have hWb : aW ≠ b := fun e => hW (e ▸ hb)
  rw [ltA, wp_seqs_cons (List.cons_ne_nil _ _)]
  refine WP.mono (VG.Proof.Rsa.X86.KeyRt.sub3_ok h.ws (o := aW) (a := a) (b := b) (by decide) na nb h.top)
    fun t1 ⟨h1, k1, v1, b1, r1⟩ => ?_
  have g1 : Stg g s0 A live c t1 :=
    h.nextR h1 k1 (by decide) (by simp) r1 subRegs_body
      (h.arrs_keepR k1 (fun j hj e => hW (by simp at e; exact e ▸ hj)) (by simp)) h.live_lt
      (h.vd_keepR k1 (by decide) (by simp)) (h.mask_keepR k1 (by simp))
  rw [wp_seqs_cons (List.cons_ne_nil _ _)]
  refine WP.mono (VG.Proof.Rsa.X86.KeyRt.storeSlot_ok h1 (d := sF) (by decide) .ebx) fun t2 ⟨h2, k2, e2, r2⟩ => ?_
  have g2 : Stg g s0 A live c t2 :=
    g1.next h2 k2 (by simp) (by decide) r2 (by simp) (g1.arrs_keep k2 (by simp) (by decide))
      g1.live_lt (g1.vd_keep k2 (by simp) (by decide)) (g1.mask_keep k2 (by decide))
  refine g2.acc_ok ?_
  rw [e2]
  have hb' := borrow_iff (P := 2 ^ (32 * g.w)) v1 (val32_lt _ _ _ _) b1
  rw [h.arrs.get ha, h.arrs.get hb] at hb'
  by_cases hlt : A a < A b
  · have : (t1.gpr .ebx).toNat = 1 := by have := (not_congr hb').mpr (by omega_using [hlt]); omega_using [b1, this]
    simp [hlt, this]
  · have : (t1.gpr .ebx).toNat = 0 := hb'.mpr (by omega_using [hlt])
    simp [hlt, this]

/-- `eqA a b`: the mask and'ed with `[a] = [b]`. -/
theorem Stg.eqA_ok {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) {k : Nat} (hk : g.k = k) {a b : Nat} (ha : a ∈ live) (hb : b ∈ live) (hW : aW ∉ live) :
    WP isa (seqs (eqA g.full a b k)) s (Stg g s0 A live (c && decide (A a = A b))) := by
  subst hk
  have na := h.live_lt a ha
  have nb := h.live_lt b hb
  have hWa : aW ≠ a := fun e => hW (e ▸ ha)
  have hWb : aW ≠ b := fun e => hW (e ▸ hb)
  rw [eqA, wp_seqs_cons (List.cons_ne_nil _ _)]
  refine WP.mono (VG.Proof.Rsa.X86.KeyRt.eqS_ok h.ws (d := sF) (a := a) (b := b) (t := aW) (by decide) na nb hWa hWb
    (by decide) h.top) fun t1 ⟨h1, k1, e1, r1⟩ => ?_
  have g1 : Stg g s0 A live c t1 :=
    h.nextR h1 k1 (by decide) (by decide) r1 opRegs_body
      (h.arrs_keepR k1 (fun j hj e => hW (by simp at e; exact e ▸ hj)) (by decide)) h.live_lt
      (h.vd_keepR k1 (by decide) (by decide)) (h.mask_keepR k1 (by decide))
  refine g1.acc_ok ?_
  rw [e1, h.arrs.get ha, h.arrs.get hb]
  by_cases he : A a = A b <;> simp [he]

end VG.Proof.Rsa.X86.KeyCheck

end

end

/-! # The checks of an RSA key on i686: the word steps on `Stg`

The products (`mulWide`, `mulShort`), the product compared with `n`
(`eqWide`), the guard (`balanced`), the branch on it (`ifBalanced`), and
the remainder by word steps (`wordMod`), each from `Stg` to `Stg`.
-/

@[expose] public section

namespace VG.Proof.Rsa.X86.KeyCheck
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86
open VG.Impl.Rsa.X86.Keys hiding slot
open VG.Impl.Rsa.X86.KeyCheck VG.Impl.Rsa.X86.KeyCheckRt
open VG.Proof.Rsa.X86.Keys
open VG.Proof.Rsa.X86.WordRt (MLen wq mw Bal Top val32_low top_iff sub0_beq)

theorem wordRegs_body : ∀ x ∈ [.eax, .ebx, .ecx, .edx, .esi, .ebp], x ∈ bodyRegs := by decide

theorem pLen_le_ws (full : Bool) (k : Nat) : pLenArg full k ≤ (lay full k).ws := by
  cases full <;> simp only [pLenArg, lay, scratchArg, Bool.false_eq_true, ↓reduceIte] <;> omega_using []

theorem qLen_le_ws (full : Bool) (k : Nat) : qLenArg full ≤ (lay full k).ws := by
  cases full <;> simp only [qLenArg, lay, scratchArg, Bool.false_eq_true, ↓reduceIte] <;> omega_using []

/-- `p`'s length argument, in the checks. -/
theorem Geo.pLen_le {g : Geo} (hk : g.k = 0) : pLenArg g.full ≤ g.L.ws := by
  rw [Geo.L, hk]; exact pLen_le_ws g.full 0

/-- An argument from where the checks started. -/
theorem Stg.arg {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) {i : Nat} {x : BitVec 32}
    (a : VG.Proof.Bignum.X86.CallArgument s0 g.B g.Z i x) (hi : i ≤ g.L.ws) :
    VG.Proof.Bignum.X86.CallArgument s g.B g.Z i x := by
  have far : RetFar g.B (s0.gpr .esp) g.Z := by rw [← h.esp]; exact h.ws.retFar
  have far' : RetFar g.B (s0.gpr .esp - 4) g.Z := by rw [← h.esp]; exact Scr.ret_far4 h.ws.ws.workspace
  have hdZ := h.ws.ws.hdr_le
  have sp8 : 8 ≤ (s0.gpr .esp).toNat := by have := h.ws.ws.workspace.stk.1; rw [h.esp] at this; omega_using [this]
  refine a.frame h.rest (by decide) (h.keep.frame far far' (fun j hj => h.ws.ws.arr_fit (List.mem_range.mp hj))
    (fun d hd => Nat.le_trans (bodySlots_hdr d hd) hdZ)) fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact a.stack.apart
  · exact VG.Proof.Rsa.X86.KeyRt.stackArg_ret (by omega_using [sp8]) (by have := h.tp.2; omega_using [this, hi])
  · exact stackArg_ret4 sp8 (by have := h.tp.2; omega_using [this, hi])

/-- `mulWide o a b`: `[a] [b]`, `2 w` words from array `o` on. -/
theorem Stg.mulWide_ok {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) {k : Nat} (hk : g.k = k) {o a b : Nat} (ho : o + 1 < nArr) (ha : a ∈ live) (hb : b ∈ live)
    (hol : ∀ j ∈ live, j ≠ o ∧ j ≠ o + 1) (hv : o ≠ aVD ∧ o + 1 ≠ aVD) :
    WP isa (VG.Impl.Rsa.X86.WordModRt.mulWide (lay g.full k) o a b) s fun t => Stg g s0 A live c t ∧
      val32 t.mem g.B (arr g.w o) (2 * g.w) = A a * A b := by
  subst hk
  refine WP.mono (VG.Proof.Rsa.X86.WordRt.mulWide_ok h.ws ho (h.live_lt a ha) (h.live_lt b hb)
    (hol a ha).1 (hol a ha).2 (hol b hb).1 (hol b hb).2) fun t ⟨ht, k, e, r⟩ => ⟨?_, ?_⟩
  · refine h.next ht k (by simp; omega_using [ho]) (by decide) r wordRegs_body
      (h.arrs_keep k (fun j hj => by simp [(hol j hj).1, (hol j hj).2]) (by decide)) h.live_lt
      (h.vd_keep k (by simp [hv.1, hv.2]) (by decide)) (h.mask_keep k (by decide))
  · rw [e, h.arrs.get ha, h.arrs.get hb]

/-- `mulHalf o a b`: `[a] [b]` where both are below `2^(32 (w / 2))`, `2 w` words from array `o` on. -/
theorem Stg.mulHalf_if_ok {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) {k : Nat} (hk : g.k = k) {o a b : Nat} (ho : o + 1 < nArr) (ha : a ∈ live) (hb : b ∈ live)
    (hol : ∀ j ∈ live, j ≠ o ∧ j ≠ o + 1) (hv : o ≠ aVD ∧ o + 1 ≠ aVD) :
    WP isa (VG.Impl.Rsa.X86.WordModRt.mulHalf (lay g.full k) o a b) s fun t => Stg g s0 A live c t ∧
      (A a < 2 ^ (32 * (g.w / 2)) → A b < 2 ^ (32 * (g.w / 2)) →
        val32 t.mem g.B (arr g.w o) (2 * g.w) = A a * A b) := by
  subst hk
  refine WP.mono (VG.Proof.Rsa.X86.WordRt.mulHalf_ok h.ws ho (h.live_lt a ha) (h.live_lt b hb)
    (hol a ha).1 (hol a ha).2 (hol b hb).1 (hol b hb).2) fun t ⟨ht, k, e, r⟩ => ⟨?_, fun hA hB => ?_⟩
  · refine h.next ht k (by simp; omega_using [ho]) (by decide) r wordRegs_body
      (h.arrs_keep k (fun j hj => by simp [(hol j hj).1, (hol j hj).2]) (by decide)) h.live_lt
      (h.vd_keep k (by simp [hv.1, hv.2]) (by decide)) (h.mask_keep k (by decide))
  · have ea : val32 s.mem g.B (arr g.w a) g.w = A a := h.arrs.get ha
    have eb : val32 s.mem g.B (arr g.w b) g.w = A b := h.arrs.get hb
    rw [e, VG.Proof.Rsa.X86.WordRt.val32_low_of_lt (n := g.w) (Nat.div_le_self _ _) (by rw [ea]; exact hA), ea,
      VG.Proof.Rsa.X86.WordRt.val32_low_of_lt (n := g.w) (Nat.div_le_self _ _) (by rw [eb]; exact hB), eb]

/-- `mulHalf o a b`: `[a] [b]`, both below `2^(32 (w / 2))`, `2 w` words from array `o` on. -/
theorem Stg.mulHalf_ok {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) {k : Nat} (hk : g.k = k) {o a b : Nat} (ho : o + 1 < nArr) (ha : a ∈ live) (hb : b ∈ live)
    (hol : ∀ j ∈ live, j ≠ o ∧ j ≠ o + 1) (hv : o ≠ aVD ∧ o + 1 ≠ aVD)
    (hA : A a < 2 ^ (32 * (g.w / 2))) (hB : A b < 2 ^ (32 * (g.w / 2))) :
    WP isa (VG.Impl.Rsa.X86.WordModRt.mulHalf (lay g.full k) o a b) s fun t => Stg g s0 A live c t ∧
      val32 t.mem g.B (arr g.w o) (2 * g.w) = A a * A b :=
  WP.mono (h.mulHalf_if_ok hk ho ha hb hol hv) fun _ ⟨ht, e⟩ => ⟨ht, e hA hB⟩

/-- Two words are the number, when it is below `2^64`. -/
theorem val32_two {m : Mem} {B : Addr} {w j : Nat} (hw : 2 ≤ w) (hl : num m B w j < 2 ^ 64) :
    val32 m B (arr w j) 2 = num m B w j :=
  val32_low hw hl

/-- `mulShort o a b`: `[a] [b]`, `[b] < 2^64`, `w + 2` words from array `o` on. -/
theorem Stg.mulShort_ok {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) {k : Nat} (hk : g.k = k) {o a b : Nat} (ho : o + 1 < nArr) (ha : a ∈ live) (hb : b ∈ live)
    (hol : ∀ j ∈ live, j ≠ o ∧ j ≠ o + 1) (hv : o ≠ aVD ∧ o + 1 ≠ aVD) (hw2 : 2 ≤ g.w) :
    WP isa (VG.Impl.Rsa.X86.WordModRt.mulShort (lay g.full k) o a b) s fun t => Stg g s0 A live c t ∧
      (A b < 2 ^ 64 → val32 t.mem g.B (arr g.w o) (g.w + 2) = A a * A b) := by
  subst hk
  refine WP.mono (VG.Proof.Rsa.X86.WordRt.mulShort_ok h.ws hw2 ho (h.live_lt a ha) (h.live_lt b hb)
    (hol a ha).1 (hol a ha).2 (hol b hb).1 (hol b hb).2) fun t ⟨ht, k, e, r⟩ => ⟨?_, ?_⟩
  · refine h.next ht k (by simp; omega_using [ho]) (by decide) r wordRegs_body
      (h.arrs_keep k (fun j hj => by simp [(hol j hj).1, (hol j hj).2]) (by decide)) h.live_lt
      (h.vd_keep k (by simp [hv.1, hv.2]) (by decide)) (h.mask_keep k (by decide))
  · intro hB
    have gb := h.arrs.get hb
    rw [e, h.arrs.get ha, val32_two hw2 (by rw [gb]; exact hB), gb]

/-- `eqWide sF o n`: whether the `2 w` words from array `o` on are `[n]`, into `sF`. -/
theorem Stg.eqWide_ok {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) {k : Nat} (hk : g.k = k) {o n : Nat} (ho : o + 1 < nArr) (hn : n ∈ live) :
    WP isa (VG.Impl.Rsa.X86.WordModRt.eqWide (lay g.full k) sF o n) s fun t => Stg g s0 A live c t ∧
      slot t.mem g.B sF = if val32 s.mem g.B (arr g.w o) (2 * g.w) = A n then 1 else 0 := by
  subst hk
  refine WP.mono (VG.Proof.Rsa.X86.WordRt.eqWide_ok h.ws ho (h.live_lt n hn) (by decide))
    fun t ⟨ht, k, e, r⟩ => ⟨?_, ?_⟩
  · refine h.next ht k (by simp) (by decide) r (by decide)
      (h.arrs_keep k (by simp) (by decide)) h.live_lt (h.vd_keep k (by simp) (by decide)) (h.mask_keep k (by decide))
  · rw [e, h.arrs.get hn]

/-- `balanced`: the guard into `sG`, of `n_len` (argument 1), `p_len`, `q_len` and `n`'s top word. -/
theorem Stg.balanced_ok {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) (hk : g.k = 0) {ap aq : Nat}
    (cp : VG.Proof.Bignum.X86.CallArgument s g.B g.Z (pLenArg g.full) (BitVec.ofNat 32 ap))
    (cq : VG.Proof.Bignum.X86.CallArgument s g.B g.Z (qLenArg g.full) (BitVec.ofNat 32 aq))
    (hap : ap ≤ 1024) (haq : aq ≤ 1024) (hn : aN ∈ live) :
    WP isa (.block (VG.Impl.Rsa.X86.WordModRt.balanced (lay g.full) 1 (pLenArg g.full) (qLenArg g.full) aN sG)) s
      fun t => Stg g s0 A live c t ∧ ∃ an, an ≤ 1024 ∧
        VG.Proof.Bignum.X86.CallArgument s g.B g.Z 1 (BitVec.ofNat 32 an) ∧
        VG.Proof.Rsa.X86.KeyRt.kw (g.L.toLen an) = g.w ∧
        (slot t.mem g.B sG = 0 ↔ Bal an ap aq (mw s.mem g.B g.w aN (g.w - 1))) := by
  rw [show lay g.full = g.L by rw [Geo.L, hk]]
  obtain ⟨an, han, hkw, cn⟩ := h.ws.lenArg
  rw [show g.L.len = 1 by simp only [Geo.L, hk, lay]] at cn
  refine WP.mono (VG.Proof.Rsa.X86.WordRt.balanced_ok h.ws cn cp cq han hap haq (h.live_lt aN hn) (by decide))
    fun t ⟨ht, k, e, r⟩ => ⟨?_, an, han, cn, hkw, e⟩
  refine h.next ht k (by simp) (by decide) r (by decide)
    (h.arrs_keep k (by simp) (by decide)) h.live_lt (h.vd_keep k (by simp) (by decide)) (h.mask_keep k (by decide))

/-- `ifBalanced sG word other`: `word` where `sG` is zero, else `other`. -/
theorem Stg.ifBalanced_ok {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) {P : Prop} (hg : slot s.mem g.B sG = 0 ↔ P) {W O : Prog isa} {Q : State → Prop}
    (hW : P → ∀ u, Stg g s0 A live c u → WP isa W u Q) (hO : ¬P → ∀ u, Stg g s0 A live c u → WP isa O u Q) :
    WP isa (VG.Impl.Rsa.X86.WordModRt.ifBalanced sG W O) s Q := by
  unfold VG.Impl.Rsa.X86.WordModRt.ifBalanced
  refine WP.seq (wp_movS (readSrc_sc h.ws.ws.workspace (by have := h.ws.ws.hdr_le; unfold sG hdr at *; omega_using [this]))
    fun u U _ => wp_cmpi fun t T _ z => WP.block_nil ?_)
  have ht : Stg g s0 A live c t :=
    (h.regs U.keeps U.mem (by decide)).regs (T.keeps []) T.mem (by decide)
  have ev : u.gpr .eax = s.mem.readW (off g.B sG) 32 := U.gpr
  have sl : slot s.mem g.B sG = (s.mem.readW (off g.B sG) 32).toNat := rfl
  refine WP.ite _ (by change t.zf = _; exact z) (fun hb => hW (hg.mp ?_) t ht) (fun hb => hO (fun p => ?_) t ht)
  · rw [ev, sub0_beq, decide_eq_true_iff] at hb
    rw [sl, hb]
  · rw [ev, sub0_beq, decide_eq_false_iff_not] at hb
    exact hb (by rw [← sl]; exact hg.mpr p)

/-- `wordMod x r m top`: `[r] = X mod [m]`, `X` the dividend's words from array `x` on (`w`, or
`W' + k` for `top = some k`), by word steps, `m` of `p`'s length `W'` words, when the top bit of its
`W'` words is set (and `m` is then left as it was). -/
theorem Stg.wordMod_ok {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) {k : Nat} (hk : g.k = k) {x r m ap : Nat} {top : Option Nat}
    (hm : MLen s0 g.B g.Z (pLenArg g.full k) ap) (h4 : 4 ≤ wq ap) (hw : wq ap ≤ g.w)
    (htop : ∀ k, top = some k → wq ap + k ≤ g.w)
    (hx : x < nArr) (hr : r < nArr) (hmL : m ∈ live)
    (hl : ∀ j ∈ live, j ≠ r ∧ j ≠ aT) (hrm : r ≠ m) (hrT : r ≠ aT) (hmT : m ≠ aT)
    (hxr : r ≠ x) (hxt : aT ≠ x) (hxm : m ≠ x)
    (hv : m ≠ aVD ∧ r ≠ aVD) :
    WP isa (wordMod g.full x r m top k) s fun t => ∃ M R,
      (Top (wq ap) (A m) →
        M = A m ∧ R = val32 s.mem g.B (arr g.w x) (VG.Proof.Rsa.X86.WordRt.xw g.len ap top) % A m) ∧
      Stg g s0 (upd (upd A m M) r R) (r :: live) c t := by
  subst hk
  have hmN := h.live_lt m hmL
  have fm := h.ws.ws.fit64 hmN
  refine WP.mono (VG.Proof.Rsa.X86.WordRt.wordMod_ok h.ws ⟨h.arg hm.arg (pLen_le_ws g.full g.k), hm.le⟩ hx hr hmN (by decide) hrT hmT hrm hxr hxt hxm
    h4 hw htop) fun t ⟨ht, k, wk, wtop, wr, K⟩ => ⟨num t.mem g.B g.w m, num t.mem g.B g.w r, ?_, ?_⟩
  · intro ⟨lo, hi⟩
    have gm := h.arrs.get hmL
    have hpos : 0 < wq ap := by omega_using [h4]
    -- `m`'s words from `W'` on are zero, its word `W' - 1` has its top bit set.
    have low : val32 s.mem g.B (arr g.w m) (wq ap) = A m := by
      rw [val32_low hw (by change num s.mem g.B g.w m < _; rw [gm]; exact hi)]; exact gm
    have topw : 2 ^ 31 ≤ mw s.mem g.B g.w m (wq ap - 1) := (top_iff hpos).mpr (by rw [low]; exact lo)
    have tlt : mw s.mem g.B g.w m (wq ap - 1) < 2 ^ 32 := (s.mem.readW _ 32).isLt
    have same : ∀ i, i < g.w + 2 → mw t.mem g.B g.w m i = mw s.mem g.B g.w m i := fun i hi' => by
      by_cases e : i = wq ap - 1
      · subst e
        have key : ∀ T : Nat, 2 ^ 31 ≤ T → T < 2 ^ 32 → T % 2 ^ 31 + 2 ^ 31 = T := fun T a b => by omega_using [a, b]
        rw [wtop]; exact key _ topw tlt
      · exact wk i hi' e
    have numEq : ∀ n, n ≤ g.w → val32 t.mem g.B (arr g.w m) n = val32 s.mem g.B (arr g.w m) n :=
      fun n hn => val32_congr (k := n) fun i (hi' : i < n) => same i (by omega_using [hn, hi'])
    refine ⟨(numEq g.w (Nat.le_refl _)).trans gm, ?_⟩
    rw [wr, numEq _ hw, low]
  · refine h.next ht k (by
        intro j hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl
        · exact hmN
        · exact hr
        · decide) (by decide) K wordRegs_body ?_ ?_
      (h.vd_keep k (by simp [hv.1, hv.2]; decide) (by decide)) (h.mask_keep k (by decide))
    · exact (h.arrs_write k rfl (fun j hj => by
        by_cases e : j = m
        · exact .inl e
        · exact .inr (by simp [e, (hl j hj).1, (hl j hj).2]))
        (by decide)).add rfl
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact hr
      · exact h.live_lt j hj'

end VG.Proof.Rsa.X86.KeyCheck

end

end

/-! # Initial state for i686 RSA key validation -/

@[expose] public section
namespace VG.Proof.Rsa.X86.KeyCheck
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86
open VG.Impl.Rsa.X86.Keys hiding slot
open VG.Impl.Rsa.X86.KeyCheck VG.Impl.Rsa.X86.KeyCheckRt
open VG.Proof.Rsa.X86.Keys

structure BodyIn (g : Geo) (v : Vals) (s : State) : Prop where
  ws : VG.Proof.Rsa.X86.KeyRt.RtWs g.L s g.B g.Z g.len nArr
  arrs : Arrs s.mem g.B g.w (vals v) (List.range nArr)
  vdTop : w32 s.mem g.B (arr g.w aVD + 4 * g.w) = 0
  /-- `q`'s length argument, whose bytes bound `q`. -/
  qLen : ∃ a, 1 ≤ a ∧ a ≤ 1024 ∧ v.q < 2 ^ (8 * a) ∧
    VG.Proof.Bignum.X86.CallArgument s g.B g.Z (qLenArg g.full) (BitVec.ofNat 32 a)
  /-- `p`'s. -/
  pLen : ∃ a, 1 ≤ a ∧ a ≤ 1024 ∧ v.p < 2 ^ (8 * a) ∧
    VG.Proof.Bignum.X86.CallArgument s g.B g.Z (pLenArg g.full) (BitVec.ofNat 32 a)
  /-- The stack arguments above a call's return address. -/
  tp : VG.Proof.Rsa.X86.KeyRt.RtTop g.L s
  /-- The stack the calls use, apart from the working space. -/
  room : StkOkD (24 - 4 * g.k) (s.gpr .esp) g.B g.Z

abbrev live0 : List Nat := [aZ, aOne, aN, aE, aP, aQ, aDP, aDQ, aQI, aD]

theorem first_ok {g : Geo} {v : Vals} {s : State} (h : BodyIn g v s) {k : Nat} (hk : g.k = k) :
    WP isa (.seq (.block (VG.Impl.Rsa.X86.KeyRt.setOne (lay g.full k) aOne))
      (.block (VG.Impl.Rsa.X86.KeyRt.bitOf (lay g.full k) sMask aP))) s
      (Stg g s (upd (vals v) aOne 1) live0 (decide (v.p % 2 = 1))) := by
  subst hk
  rw [WP.seq_iff]
  refine WP.mono (VG.Proof.Rsa.X86.KeyRt.setOne_ok h.ws (j := aOne) (by decide)) fun s4 ⟨h4, k4, e4, r4⟩ => ?_
  refine WP.mono (VG.Proof.Rsa.X86.KeyRt.bitOf_ok h4 (j := aP) (by decide) (by decide)) fun t ⟨ht, k5, e5, r5⟩ => ?_
  have a3 : Arrs s.mem g.B g.w (vals v) live0 := h.arrs.sub (by decide)
  have a4 : Arrs s4.mem g.B g.w (upd (vals v) aOne 1) live0 := by
    refine a3.write k4 h.ws.ws ?_ (by decide) (by simp)
    rw [e4, a3.get (by decide), show vals v aOne = 0 by rfl]
  have p4 : num s4.mem g.B g.w aP = v.p := by rw [a4.get (by decide)]; rfl
  refine ⟨ht, ((k4.mono (by decide) (by simp)).trans (k5.mono (by simp) (by decide))).keepR.keepS g.k
      (fun _ h => h) (fun _ h => h),
    (r4.mono (by decide)).trans (r5.mono (by decide)), a4.keep k5 ht.ws (by decide) (by decide),
    by decide, ?_, ?_, h.tp, h.room⟩
  · rw [k5.word (by unfold S Geo.w; omega_using []) (by simp) (by decide) (h.ws.ws.fit64 (by decide)),
      k4.word (by unfold S Geo.w; omega_using []) (by decide) (by simp) (h.ws.ws.fit64 (by decide)), h.vdTop]
  · rw [e5, p4]
    rcases Nat.mod_two_eq_zero_or_one v.p with e | e <;> simp [e]

/-- The arrays after `start`. -/
abbrev aStart (v : Vals) : Nat → Nat := upd (vals v) aOne 1

/-- `start`: `1`, and the mask of `p` odd and `p q = n`. -/
theorem start_ok {g : Geo} {v : Vals} {s : State} (h : BodyIn g v s) (hk : g.k = 0) :
    WP isa (start g.full) s (Stg g s (aStart v) live0 (decide (v.p % 2 = 1) && decide (v.p * v.q = v.n))) := by
  unfold start
  rw [wp_seqs_cons (List.cons_ne_nil _ _)]
  have f := first_ok h hk
  rw [WP.seq_iff] at f
  refine WP.mono f fun u hu => ?_
  rw [wp_seqs_cons (List.cons_ne_nil _ _)]
  refine WP.mono hu fun t ht => ?_
  rw [wp_seqs_cons (List.cons_ne_nil _ _)]
  -- The guard, then the product: over the primes' `w / 2` words where it holds.
  obtain ⟨ap, -, hap, plt, parg⟩ := h.pLen
  obtain ⟨aq, -, haq, qlt, qarg⟩ := h.qLen
  refine WP.mono (ht.balanced_ok hk (ht.arg parg (Geo.pLen_le hk)) (ht.arg qarg (qLen_le_ws g.full g.k)) hap haq
    (by decide))
    fun t7 ⟨h7, an, _, _, hkw, hg⟩ => ?_
  rw [wp_seqs_cons (List.cons_ne_nil _ _)]
  refine WP.mono (h7.ifBalanced_ok hg (Q := fun t1 => Stg g s (aStart v) live0 (decide (v.p % 2 = 1)) t1 ∧
      val32 t1.mem g.B (arr g.w aVQ) (2 * g.w) = aStart v aP * aStart v aQ)
    (fun bal u hu => ?_) fun _ u hu => hu.mulWide_ok hk (o := aVQ) (a := aP) (b := aQ) (by decide) (by decide)
      (by decide) (by decide) (by decide)) fun t1 ⟨h1, e1⟩ => ?_
  · obtain ⟨h8, hpa, hqa, -, -⟩ := bal
    have hkw' : VG.Proof.Rsa.X86.KeyRt.kw an = g.w := hkw
    have hw : g.w = an / 4 := by
      rw [← hkw']
      simp only [VG.Proof.Rsa.X86.KeyRt.kw, Spec.Rsa.modulusWords]; omega_using [h8]
    have e8 : 32 * (g.w / 2) = 8 * ap := by omega_using [h8, hpa, hw]
    exact hu.mulHalf_ok hk (o := aVQ) (a := aP) (b := aQ) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by show v.p < _; rw [e8]; exact plt) (by show v.q < _; rw [e8, show 8 * ap = 8 * aq by omega_using [hpa, hqa]]; exact qlt)
  rw [wp_seqs_cons (List.cons_ne_nil _ _)]
  refine WP.mono (h1.eqWide_ok hk (o := aVQ) (n := aN) (by decide) (by decide)) fun t2 ⟨h2, e2⟩ => ?_
  refine h2.acc_ok ?_
  rw [e2, e1]
  change (if v.p * v.q = v.n then 1 else 0) = _
  by_cases hh : v.p * v.q = v.n <;> simp [hh]
end VG.Proof.Rsa.X86.KeyCheck

/-! # The checks of an RSA key on i686: a call of a piece of the steps

A piece the checks call (`Code.call`) runs from `State.callEntry` with every
stack argument one slot further (`Geo.inner`): `Stg.enter` is `Stg` there,
and `Stg.call_ok` brings the piece's `Stg` back to the caller's, its frame
then one with the piece's return addresses below the caller's.
-/

@[expose] public section
namespace VG.Proof.Rsa.X86.KeyCheck
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86
open VG.Impl.Rsa.X86.Keys hiding slot
open VG.Impl.Rsa.X86.KeyCheck VG.Impl.Rsa.X86.KeyCheckRt
open VG.Proof.Rsa.X86.Keys
open VG.Proof.Rsa.X86.KeyRt (RtWs RtTop)
open VG.Proof.Bignum.X86 (CallArgument)
open VG.Proof.Rsa.X86.WordRt (MLen)

/-- A stack argument, one slot further from a called function's entry. -/
theorem callArg_callEntry {s : State} {B : Addr} {Z i : Nat} {v : BitVec 32} (h : CallArgument s B Z i v)
    (sp4 : 4 ≤ (s.gpr .esp).toNat) (top : (s.gpr .esp).toNat + 4 + 4 * i + 4 ≤ 2 ^ 32) :
    CallArgument s.callEntry B Z (i + 1) v := by
  have w := VG.Proof.Rsa.X86.KeyRt.CallArgument.withRet h sp4 top (s.unknowns 0)
  have ea : VG.Proof.Dsa.X86.stackAddress s.callEntry (i + 1) =
      VG.Proof.Dsa.X86.stackAddress (VG.Proof.Rsa.X86.KeyRt.withRet s (s.unknowns 0)) i := by
    simp only [VG.Proof.Dsa.X86.stackAddress, VG.X86.addr, State.callEntry_esp]
    apply congrArg (BitVec.setWidth 64)
    bv_omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [ea, State.callEntry_rd, State.callEntry_wr]; exact w.stack.read
  · rw [ea]; exact w.stack.apart
  · unfold VG.Proof.Dsa.X86.stackValue; rw [ea, State.callEntry_mem]; exact w.value

/-- A stack argument of a called function, the caller's on its return. -/
theorem callArg_ofCallEntry {u : State} {B : Addr} {Z i : Nat} {v : BitVec 32} {sp : BitVec 32}
    (h : CallArgument u B Z (i + 1) v) (he : u.gpr .esp = sp - 4) : CallArgument (u.setReg .esp sp) B Z i v := by
  have ea : VG.Proof.Dsa.X86.stackAddress (u.setReg .esp sp) i = VG.Proof.Dsa.X86.stackAddress u (i + 1) := by
    simp only [VG.Proof.Dsa.X86.stackAddress, VG.X86.addr, VG.X86.RegUpd.gpr_setReg_self, he]
    apply congrArg (BitVec.setWidth 64)
    bv_omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [ea, VG.X86.RegUpd.rd_setReg, VG.X86.RegUpd.wr_setReg]; exact h.stack.read
  · rw [ea]; exact h.stack.apart
  · unfold VG.Proof.Dsa.X86.stackValue; rw [ea, VG.X86.RegUpd.mem_setReg]; exact h.value

/-- The working space's facts at a called function's entry. -/
theorem RtWs.callEntry {full : Bool} {k : Nat} {s : State} {B : Addr} {Z len N : Nat}
    (h : RtWs (lay full k) s B Z len N) (room : StkOkD 24 (s.gpr .esp) B Z) (tp : RtTop (lay full k) s) :
    RtWs (lay full (k + 1)) s.callEntry B Z len N := by
  have sp4 : 4 ≤ (s.gpr .esp).toNat := by have := room.1; omega_using [this]
  have e4 : (s.callEntry.gpr .esp).toNat = (s.gpr .esp).toNat - 4 := by rw [State.callEntry_esp]; bv_omega
  obtain ⟨a, l, e, c⟩ := h.lenArg
  have eL : (lay full k).len + 1 = (lay full (k + 1)).len := by simp only [lay]; omega_using []
  have eW : (lay full k).ws + 1 = (lay full (k + 1)).ws := by simp only [lay]; omega_using []
  refine ⟨⟨⟨?_, ?_, h.ws.workspace.nowrap, ?_⟩, h.ws.fits, h.ws.wpos, h.ws.wle⟩,
    ⟨a, l, e, eL ▸ callArg_callEntry c sp4 tp.1⟩, eW ▸ callArg_callEntry h.wsArg sp4 tp.2, h.lenLe,
    by simp only [lay]; omega_using []⟩
  · rw [State.callEntry_gpr _ (by decide)]; exact h.ws.workspace.edi
  · rw [State.callEntry_wr]; exact h.ws.workspace.wr
  · obtain ⟨r1, r2⟩ := room
    refine ⟨by rw [e4]; omega_using [r1], ?_⟩
    rw [e4]; omega_using [r1, r2]

/-- The working space's facts on a called function's return, from what they were at its end. -/
theorem RtWs.ofCallEntry {full : Bool} {k : Nat} {u : State} {B : Addr} {Z len N : Nat} {sp : BitVec 32}
    (h : RtWs (lay full (k + 1)) u B Z len N) (he : u.gpr .esp = sp - 4) (stk : StkOkD 20 sp B Z) :
    RtWs (lay full k) (u.setReg .esp sp) B Z len N := by
  obtain ⟨a, l, e, c⟩ := h.lenArg
  have eL : (lay full (k + 1)).len = (lay full k).len + 1 := by simp only [lay]; omega_using []
  have eW : (lay full (k + 1)).ws = (lay full k).ws + 1 := by simp only [lay]; omega_using []
  rw [eL] at c
  have cw := h.wsArg
  rw [eW] at cw
  refine ⟨⟨⟨?_, ?_, h.ws.workspace.nowrap, ?_⟩, h.ws.fits, h.ws.wpos, h.ws.wle⟩,
    ⟨a, l, e, callArg_ofCallEntry c he⟩, callArg_ofCallEntry cw he, h.lenLe, by simp only [lay]; omega_using []⟩
  · rw [VG.X86.RegUpd.gpr_setReg_of_ne _ _ (by decide)]; exact h.ws.workspace.edi
  · rw [VG.X86.RegUpd.wr_setReg]; exact h.ws.workspace.wr
  · rw [VG.X86.RegUpd.gpr_setReg_self]; exact stk

/-- `Stg` at the entry of a piece the checks call. -/
theorem Stg.enter {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) (hk : g.k = 0) : Stg g.inner s.callEntry A live c s.callEntry := by
  have room : StkOkD 24 (s.gpr .esp) g.B g.Z := by have := h.room; rw [hk, h.esp] at *; exact this
  have sp4 : 4 ≤ (s.gpr .esp).toNat := by have := room.1; omega_using [this]
  have e4 : (s.callEntry.gpr .esp).toNat = (s.gpr .esp).toNat - 4 := by rw [State.callEntry_esp]; bv_omega
  have far := h.ws.retFar
  obtain k : KeepR g.B g.w [] [] (s.gpr .esp) s.mem s.callEntry.mem := KeepR.ofRet far (s.unknowns 0)
  refine ⟨RtWs.callEntry h.ws room h.top, KeepS.refl _ _ _ _ _ _ _, Keeps.refl _ _,
    h.arrs_keepR k (by simp) (by simp), h.live_lt, h.vd_keepR k (by simp) (by simp), h.mask_keepR k (by simp), ?_, ?_⟩
  · have := h.top
    unfold RtTop at this ⊢
    simp only [Geo.inner, lay] at this ⊢
    rw [e4]; omega_using [this, sp4]
  · obtain ⟨r1, r2⟩ := room
    show StkOkD (24 - 4 * (g.k + 1)) (s.callEntry.gpr .esp) g.B g.Z
    rw [hk]
    refine ⟨by rw [e4]; omega_using [r1], ?_⟩
    rw [e4]; omega_using [r1, r2]

/-- A called piece's frame keeps its caller's return address. -/
theorem call_ret {g : Geo} {s v : State} {k : Nat} (h : RtWs g.L s g.B g.Z g.len nArr)
    (hkp : KeepS g.B g.w (List.range nArr) bodySlots (s.callEntry.gpr .esp) (k + 1) s.callEntry.mem v.mem) :
    v.mem.readW ((s.gpr .esp - 4).setWidth 64) 32 = s.unknowns 0 := by
  have far := h.retFar
  have far' := Scr.ret_far4 h.ws.workspace
  have sp8 : 8 ≤ (s.gpr .esp).toNat := by have := h.ws.workspace.stk.1; omega_using [this]
  have hr : v.mem.readW ((s.gpr .esp - 4).setWidth 64) 32 =
      s.callEntry.mem.readW ((s.gpr .esp - 4).setWidth 64) 32 := by
    refine Mem.readW_congr fun i hi => hkp _ fun r hr => ?_
    have e : ofs g.B ((s.gpr .esp - 4).setWidth 64 + BitVec.ofNat 64 i) =
        ofs g.B ((s.gpr .esp - 4).setWidth 64) + i := by
      have := far.2; simp only [ofs] at this ⊢; bv_omega
    rw [e]
    rcases List.mem_append.mp hr with hr | hr
    · simp only [ranges, List.mem_append, List.mem_map] at hr
      have hZ := far.1
      rcases hr with ⟨j, hj', rfl⟩ | ⟨d, hd', rfl⟩
      · have hf : arr g.w j + S g.w ≤ g.Z := h.ws.arr_fit (List.mem_range.mp hj')
        exact .inr (by dsimp only; omega_using [hf, hZ])
      · have h1 := bodySlots_hdr d hd'; have h2 : hdr ≤ g.Z := h.ws.hdr_le
        exact .inr (by dsimp only; omega_using [h1, h2, hZ])
    · simp only [rets, Nat.add_one_ne_zero, ite_false, List.mem_singleton, State.callEntry_esp] at hr
      subst hr
      have e8 : ofs g.B ((s.gpr .esp - 4 - 4).setWidth 64) + 4 = ofs g.B ((s.gpr .esp - 4).setWidth 64) := by
        have f1 := far.1
        have f2 := far'.2
        have hz : hdr ≤ g.Z := h.ws.hdr_le
        unfold hdr at hz
        have ea : ((s.gpr .esp - 4 - 4).setWidth 64).toNat = (s.gpr .esp).toNat - 8 := by bv_omega
        have eb : ((s.gpr .esp - 4).setWidth 64).toNat = (s.gpr .esp).toNat - 4 := by bv_omega
        simp only [ofs, BitVec.toNat_sub, ea, eb] at f1 f2 ⊢
        have hB := g.B.isLt
        omega
      exact .inr (by dsimp only; rw [e8]; exact Nat.le_add_right _ _)
  rw [hr, State.callEntry_mem]
  exact Mem.readW_writeW_self32 _ _ _

/-- The registers through a called piece, `esp` back. -/
theorem call_keeps {s v : State} (hr : Keeps bodyRegs s.callEntry v) : Keeps bodyRegs s (v.setReg .esp (s.gpr .esp)) := by
  refine ⟨fun r hn => ?_, ?_, ?_⟩
  · by_cases e : r = .esp
    · subst e; rw [VG.X86.RegUpd.gpr_setReg_self]
    · rw [VG.X86.RegUpd.gpr_setReg_of_ne _ _ e, hr.1 r hn, State.callEntry_gpr _ e]
  · rw [VG.X86.RegUpd.rd_setReg, hr.2.1, State.callEntry_rd]
  · rw [VG.X86.RegUpd.wr_setReg, hr.2.2, State.callEntry_wr]

/-- A called piece's frame, with the return address of its call, as its caller's. -/
theorem call_keep {g : Geo} {s v : State} {k : Nat} (far : RetFar g.B (s.gpr .esp) g.Z)
    (hkp : KeepS g.B g.w (List.range nArr) bodySlots (s.callEntry.gpr .esp) (k + 1) s.callEntry.mem v.mem) :
    KeepS g.B g.w (List.range nArr) bodySlots (s.gpr .esp) 0 s.mem v.mem := by
  have kr : KeepS g.B g.w (List.range nArr) bodySlots (s.gpr .esp) 0 s.mem s.callEntry.mem :=
    (KeepR.ofRet (js := []) (ds := []) far (s.unknowns 0)).keepS 0 (by simp) (by simp)
  rw [State.callEntry_esp] at hkp
  exact kr.trans (KeepS.ofInner hkp (fun _ h => h) (fun _ h => h))

/-- A piece the checks call, from `Stg` to `Stg`. -/
theorem Stg.call_ok {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) (hk : g.k = 0) {name : String} {body : Prog isa}
    {P : (Nat → Nat) → List Nat → Bool → Prop}
    (hb : WP isa body s.callEntry fun u => ∃ A' live' c', P A' live' c' ∧ Stg g.inner s.callEntry A' live' c' u) :
    WP isa (.call name body) s fun t => ∃ A' live' c', P A' live' c' ∧ Stg g s0 A' live' c' t := by
  refine VG.X86.WP.callBody (WP.mono hb fun u ⟨A', live', c', p, hu⟩ => ?_)
  have ue : u.gpr .esp = s.gpr .esp - 4 := by rw [hu.esp, State.callEntry_esp]
  have hkp : KeepS g.B g.w (List.range nArr) bodySlots (s.callEntry.gpr .esp) (g.k + 1) s.callEntry.mem u.mem :=
    hu.keep
  have ki := call_keep h.ws.retFar hkp
  rw [h.esp, ← hk] at ki
  refine ⟨ue, call_ret h.ws hkp, A', live', c', p, RtWs.ofCallEntry hu.ws ue h.ws.ws.workspace.stk, ?_,
    h.rest.trans (call_keeps hu.rest), ?_, hu.live_lt, ?_, ?_, h.tp, h.room⟩
  · rw [VG.X86.RegUpd.mem_setReg]; exact h.keep.trans ki
  · rw [VG.X86.RegUpd.mem_setReg]; exact hu.arrs
  · rw [VG.X86.RegUpd.mem_setReg]; exact hu.vdTop
  · rw [VG.X86.RegUpd.mem_setReg]; exact hu.mask

/-- The frame of a piece the checks call, as regions: the working space and its return address. -/
theorem KeepS.frame1 {B : Addr} {w k Z : Nat} {js ds : List Nat} {sp : BitVec 32} {m m' : Mem}
    (h : KeepS B w js ds sp (k + 1) m m') (far : RetFar B sp Z)
    (hj : ∀ j ∈ js, arr w j + S w ≤ Z) (hd : ∀ d ∈ ds, d + 4 ≤ Z) :
    Frame [⟨B, Z⟩, ⟨(sp - 4).setWidth 64, 4⟩] m m' := by
  have k' : KeepR B w js ds sp m m' := by
    have := h; simp only [KeepS, rets, Nat.add_one_ne_zero, ite_false] at this; exact this
  exact k'.frame far hj hd

/-- One call deeper than the checks. -/
theorem Geo.inner_k {g : Geo} (hg : g.k = 0) : g.inner.k = 1 := by show g.k + 1 = 1; rw [hg]

/-- The working space's facts in the checks, at their width. -/
theorem Stg.ws0 {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) (hg : g.k = 0) : RtWs (lay g.full) s g.B g.Z g.len nArr := by
  have w := h.ws
  simp only [Geo.L, hg] at w
  exact w

/-- The stack arguments in the checks, at their width. -/
theorem Stg.top0 {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) (hg : g.k = 0) : RtTop (lay g.full) s := by
  have w := h.top
  simp only [Geo.L, hg] at w
  exact w

/-- The arrays at the entry of a piece the checks call. -/
theorem Stg.num_callEntry {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) {j : Nat} (hj : j < nArr) : num s.callEntry.mem g.B g.w j = num s.mem g.B g.w j :=
  (KeepR.ofRet (js := []) (ds := []) h.ws.retFar (s.unknowns 0)).numW h.ws (by simp) (by simp) hj

/-- `p`'s length argument, at the entry of a piece the checks call. -/
theorem Stg.mlenC {g : Geo} {s0 s : State} {A : Nat → Nat} {live : List Nat} {c : Bool}
    (h : Stg g s0 A live c s) (hk : g.k = 0) {ap : Nat} (hm : MLen s0 g.B g.Z (pLenArg g.full) ap) :
    MLen s.callEntry g.B g.Z (pLenArg g.full 1) ap := by
  have sp4 : 4 ≤ (s.gpr .esp).toNat := by have := h.ws.ws.workspace.stk.1; omega_using [this]
  have hle := Geo.pLen_le hk
  have top := h.top.2
  have e : pLenArg g.full + 1 = pLenArg g.full 1 := by simp only [pLenArg]
  exact ⟨e ▸ callArg_callEntry (h.arg hm.arg hle) sp4 (by omega_using [top, hle]), hm.le⟩

end VG.Proof.Rsa.X86.KeyCheck

end
