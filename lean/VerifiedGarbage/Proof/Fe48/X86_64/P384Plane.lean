module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384N
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
public import VerifiedGarbage.Proof.Fe48.X86_64.FldLGen
import VerifiedGarbage.Proof.Framework.KernelRfl
import all Init.Data.Nat.Bitwise.Basic
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.X25519.X86_64.Iter
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Omega

-- separate module: the plane's doubling blocks, whose kernel checks build in parallel with the field identities (`PlaneOdd`)

/-!
# P-384 on x86-64 with AVX512_IFMA: doublings in the slope plane are programs of checked blocks

`lin1` and `lin2` (`Impl/Fe48/X86_64/P384Plane.lean`) with `mulNI` between and after them are a program of
`FldS.lean`'s blocks that leaves the point's four elements where it found them, in `[0, U]`, with the bias's
slot unchanged (`dbl_run`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384Plane

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384N
open VG.Impl.Fe48.X86_64.P384Plane VG.Impl.Fe48.X86_64.P384N

/-- The context after code that kept the pointers of the window and the constants, the regions, and the constants. -/
theorem ctx_of_cst {P : Par} {s t : State} (hlim : ∀ b, P.lim b = 0) (hc : Ctx P s) (hrdi : t.gpr .rdi = s.gpr .rdi)
    (hcb : t.gpr P.cb = s.gpr P.cb) (hrd : t.rd = s.rd) (hwr : t.wr = s.wr)
    (hm : ∀ i < P.cst.length, t.mem.readW (s.gpr P.cb + BitVec.ofNat 64 (8 * i)) 64 = s.mem.readW (s.gpr P.cb + BitVec.ofNat 64 (8 * i)) 64)
    : Ctx P t where
  win d hd := by rw [hwr, hrdi]; exact hc.win d hd
  small := hc.small
  rd b d _ _ h := absurd h (by rw [hlim]; omega)
  sep b d _ _ h := absurd h (by rw [hlim]; omega)
  crd d hd := by rw [hrd, hwr, hcb]; exact hc.crd d hd
  csep d hd z hz := by rw [hcb, hrdi]; exact hc.csep d hd z hz
  cst i hi := by rw [hcb, hm i hi]; exact hc.cst i hi
  cb := hc.cb

/-- The parts of the working space the doubling writes: the point's copy and the products' slot. -/
def zP : List (Nat × Nat) := [(896, 256), (1664, 256), (3264, 32)]

def parP : Par := { parC with zs := zP }

theorem parP_sub : SubZ parP.zs zN := by decide

theorem prodsP : ProdsS parP Spec.P384.p 8 8 U 7 14 0 zN sqrNI mulNI := prodsC parP_sub

theorem parL_P : ParL parP := ⟨by decide +kernel, rfl, fun _ _ => rfl⟩

/-- The bias in all four lanes of its slot. -/
def bK : List EntS := (List.range 4).map fun k => ⟨pB, k, 8, -7⟩

/-- The point `[s, η, t, H]` in `ymm0`–`ymm7`, and the bias. -/
def ptK : List EntS := [⟨0, 0, 1, 0⟩, ⟨0, 1, 1, 0⟩, ⟨0, 2, 1, 0⟩, ⟨0, 3, 1, 0⟩] ++ bK

/-- The doubling's two linear blocks. -/
def out1 : List Out := [⟨0, 0, [⟨3, 1, false⟩, ⟨0, 1, true⟩, ⟨2, 1, true⟩, ⟨4, 1, false⟩]⟩, ⟨0, 1, [⟨0, 1, false⟩, ⟨5, 1, false⟩]⟩, ⟨0, 2, [⟨3, 1, false⟩, ⟨0, 1, true⟩, ⟨6, 1, false⟩]⟩, ⟨0, 3, [⟨2, 1, false⟩, ⟨7, 1, false⟩]⟩, ⟨8, 0, [⟨3, 1, false⟩, ⟨0, 1, true⟩, ⟨2, 1, true⟩, ⟨4, 1, false⟩]⟩, ⟨8, 1, [⟨3, 1, false⟩, ⟨0, 1, true⟩, ⟨2, 1, true⟩, ⟨4, 1, false⟩]⟩, ⟨8, 2, [⟨3, 1, false⟩, ⟨0, 1, true⟩, ⟨6, 1, false⟩]⟩, ⟨8, 3, [⟨2, 1, false⟩, ⟨7, 1, false⟩]⟩, ⟨60, 0, [⟨0, 1, false⟩]⟩, ⟨60, 1, [⟨1, 1, false⟩]⟩, ⟨60, 2, [⟨2, 1, false⟩]⟩, ⟨60, 3, [⟨3, 1, false⟩]⟩, ⟨52, 0, [⟨4, 1, false⟩]⟩, ⟨52, 1, [⟨5, 1, false⟩]⟩, ⟨52, 2, [⟨6, 1, false⟩]⟩, ⟨52, 3, [⟨7, 1, false⟩]⟩]
def out2 : List Out := [⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨5, 1, false⟩]⟩, ⟨0, 2, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨10, 1, false⟩]⟩, ⟨0, 3, [⟨3, 1, false⟩]⟩, ⟨8, 0, [⟨1, 1, false⟩]⟩, ⟨8, 1, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨9, 1, false⟩]⟩, ⟨8, 2, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨10, 1, false⟩]⟩, ⟨8, 3, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨11, 1, false⟩]⟩, ⟨52, 0, [⟨8, 1, false⟩]⟩, ⟨52, 1, [⟨9, 1, false⟩]⟩, ⟨52, 2, [⟨10, 1, false⟩]⟩, ⟨52, 3, [⟨11, 1, false⟩]⟩]

def dblL : List BlkL :=
  [.lin out1 5 16 ((List.range 8).flatMap (lin1Limb pS pB)), .prod false 0 0 0, .lin out2 16 16 (lin2 pS pB), .prod false 0 0 0]

theorem dbl_run : RunL parP 8 7 14 0 16 zN ptK dblL ptK := by decide +kernel

theorem dblCode_eq : dblP.inlineAll = seqCL sqrNI mulNI dblL := by kernel_rfl

/-- A point in the slope plane: `(s, η, t, H)`. -/
structure PS (m : Nat) where
  s : Fin m
  eta : Fin m
  t : Fin m
  H : Fin m

/-- Its doubling (crypto-notes' `dbl`). -/
def PS.dbl {m : Nat} [NeZero m] (S : PS m) : PS m :=
  let w := S.H - S.s
  let e := w - S.t
  let F := S.s * e - w * w
  ⟨e * e * (S.s * e), S.eta * F, F * F, S.t * S.t * F⟩

/-- The program's values: the point's, then the bias's (zero). -/
def psV {m : Nat} [NeZero m] (S : PS m) (i : Nat) : Fin m :=
  match i with
  | 0 => S.s
  | 1 => S.eta
  | 2 => S.t
  | 3 => S.H
  | _ => 0

/-- A doubling's values. -/
theorem dblX {m : Nat} [NeZero m] (S : PS m) : ∀ i < 8, seqX (psV S) (dblL.map BlkL.blk) i = psV S.dbl i := by
  intro i hi
  obtain ⟨s, eta, t, H⟩ := S
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [dblL, List.map_cons, List.map_nil, BlkL.blk, seqX, Blk.val, outX, out1, out2,
      evF, ml4, List.getD_cons_zero, List.getD_cons_succ, psV, PS.dbl, Bool.cond_true, Bool.cond_false, Nat.reduceLT, ite_true, ite_false,
      Nat.reduceSub, Nat.reduceAdd, fin1, Fin.zero_add, Fin.one_mul]
  all_goals grind -lia

/-! ## Entry into the plane -/

/-- The entry's inputs: `x R`, `y R`, `R⁻¹` and 1 in the lanes of the slot at `pC`, and the bias. -/
def entK : List EntS := [⟨pC, 0, 1, 0⟩, ⟨pC, 1, 1, 0⟩, ⟨pC, 2, 1, 0⟩, ⟨pC, 3, 1, 0⟩] ++ bK

/-- The entry's linear blocks. -/
def eo0 : List Out := [⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩]⟩, ⟨0, 2, []⟩, ⟨0, 3, []⟩, ⟨8, 0, [⟨2, 1, false⟩]⟩, ⟨8, 1, [⟨2, 1, false⟩]⟩, ⟨8, 2, []⟩, ⟨8, 3, []⟩, ⟨68, 0, [⟨0, 1, false⟩]⟩, ⟨68, 1, [⟨1, 1, false⟩]⟩, ⟨68, 2, [⟨2, 1, false⟩]⟩, ⟨68, 3, [⟨3, 1, false⟩]⟩, ⟨52, 0, [⟨4, 1, false⟩]⟩, ⟨52, 1, [⟨5, 1, false⟩]⟩, ⟨52, 2, [⟨6, 1, false⟩]⟩, ⟨52, 3, [⟨7, 1, false⟩]⟩]

def eo1 : List Out := [⟨0, 0, [⟨1, 2, false⟩]⟩, ⟨0, 1, [⟨0, 1, false⟩, ⟨7, 1, true⟩, ⟨9, 1, false⟩]⟩, ⟨0, 2, []⟩, ⟨0, 3, []⟩, ⟨8, 0, [⟨1, 2, false⟩]⟩, ⟨8, 1, [⟨0, 3, false⟩, ⟨7, 3, false⟩]⟩, ⟨8, 2, []⟩, ⟨8, 3, []⟩, ⟨84, 0, [⟨0, 1, false⟩]⟩, ⟨84, 1, [⟨1, 1, false⟩]⟩, ⟨52, 0, [⟨8, 1, false⟩]⟩, ⟨52, 1, [⟨9, 1, false⟩]⟩, ⟨52, 2, [⟨10, 1, false⟩]⟩, ⟨52, 3, [⟨11, 1, false⟩]⟩]

def eo2 : List Out := [⟨0, 0, [⟨4, 3, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩]⟩, ⟨0, 2, [⟨0, 1, false⟩]⟩, ⟨0, 3, []⟩, ⟨8, 0, [⟨0, 1, false⟩]⟩, ⟨8, 1, [⟨1, 1, false⟩]⟩, ⟨8, 2, [⟨0, 1, false⟩]⟩, ⟨8, 3, []⟩, ⟨84, 1, [⟨5, 1, false⟩]⟩, ⟨84, 2, [⟨1, 1, false⟩]⟩, ⟨52, 0, [⟨6, 1, false⟩]⟩, ⟨52, 1, [⟨7, 1, false⟩]⟩, ⟨52, 2, [⟨8, 1, false⟩]⟩, ⟨52, 3, [⟨9, 1, false⟩]⟩]

def eo3 : List Out := [⟨0, 0, [⟨5, 1, false⟩]⟩, ⟨0, 1, [⟨0, 1, false⟩, ⟨1, 1, true⟩, ⟨7, 1, false⟩]⟩, ⟨0, 2, []⟩, ⟨0, 3, []⟩, ⟨8, 0, [⟨0, 1, false⟩, ⟨1, 1, true⟩, ⟨6, 1, false⟩]⟩, ⟨8, 1, [⟨0, 1, false⟩, ⟨1, 1, true⟩, ⟨7, 1, false⟩]⟩, ⟨8, 2, []⟩, ⟨8, 3, []⟩, ⟨84, 0, [⟨0, 1, false⟩, ⟨1, 1, true⟩, ⟨6, 1, false⟩]⟩, ⟨84, 1, [⟨4, 1, false⟩]⟩, ⟨84, 3, [⟨2, 1, false⟩]⟩, ⟨52, 0, [⟨6, 1, false⟩]⟩, ⟨52, 1, [⟨7, 1, false⟩]⟩, ⟨52, 2, [⟨8, 1, false⟩]⟩, ⟨52, 3, [⟨9, 1, false⟩]⟩]

def eo4 : List Out := [⟨0, 0, [⟨1, 1, false⟩]⟩, ⟨0, 1, [⟨5, 2, false⟩]⟩, ⟨0, 2, [⟨0, 2, false⟩, ⟨6, 1, true⟩, ⟨9, 1, false⟩]⟩, ⟨0, 3, [⟨0, 2, false⟩, ⟨6, 1, true⟩, ⟨10, 1, false⟩]⟩, ⟨8, 0, [⟨4, 1, false⟩]⟩, ⟨8, 1, [⟨0, 2, false⟩, ⟨6, 1, true⟩, ⟨8, 1, false⟩]⟩, ⟨8, 2, [⟨0, 2, false⟩, ⟨6, 1, true⟩, ⟨9, 1, false⟩]⟩, ⟨8, 3, [⟨6, 1, false⟩]⟩, ⟨52, 0, [⟨7, 1, false⟩]⟩, ⟨52, 1, [⟨8, 1, false⟩]⟩, ⟨52, 2, [⟨9, 1, false⟩]⟩, ⟨52, 3, [⟨10, 1, false⟩]⟩]

def entL : List BlkL := [.gen eo0 entIn0 entOut0, .prod false 0 0 0, .gen eo1 entIn1 entOut1, .prod false 0 0 0,
  .gen eo2 entIn2 entOut2, .prod false 0 0 0, .gen eo3 entIn3 entOut3, .prod false 0 0 0,
  .gen eo4 entIn4 entOut4, .prod false 0 0 0]

theorem ent_run : RunL parP 8 7 14 0 16 zN entK entL ptK := by decide +kernel

/-- The entry's values: crypto-notes' tangent coordinates, with `H = N q² = 2 m N - N²`. -/
def entPS {m : Nat} [NeZero m] (x y : Fin m) : PS m :=
  let q := (Fin.ofNat m 2 * y) * (Fin.ofNat m 2 * y)
  let M := (x - 1) * (Fin.ofNat m 3 * x + Fin.ofNat m 3)
  let D := Fin.ofNat m 3 * x * q - M * M
  let mm := M * D
  let N := Fin.ofNat m 2 * mm - q * q
  ⟨D * D * D, Fin.ofNat m 2 * y * N, N * N, N * (q * q)⟩

/-- The inputs' values. -/
def entV {m : Nat} [NeZero m] (X Y Ri : Fin m) (i : Nat) : Fin m :=
  match i with
  | 0 => X
  | 1 => Y
  | 2 => Ri
  | 3 => 1
  | _ => 0

theorem entX {m : Nat} [NeZero m] (X Y Ri : Fin m) : ∀ i < 8, seqX (entV X Y Ri) (entL.map BlkL.blk) i = psV (entPS (X * Ri) (Y * Ri)) i := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [entL, List.map_cons, List.map_nil, BlkL.blk, BlkL.gen, seqX, Blk.val, outX, eo0, eo1, eo2, eo3, eo4,
      evF, ml4, List.getD_cons_zero, List.getD_cons_succ, psV, entPS, entV, Bool.cond_true, Bool.cond_false, Nat.reduceLT, ite_true, ite_false,
      Nat.reduceSub, Nat.reduceAdd, fin1, Fin.zero_add, Fin.one_mul]
  all_goals grind -lia

/-- The entry's code is the blocks'. -/
theorem entCode_eq : entCode.inlineAll = seqCL sqrNI mulNI entL := by kernel_rfl

/-! ## The loop of doublings -/

section Loop
open VG.Proof.Weierstrass (Unch)
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono movRbx_ok)
open VG.Proof.Weierstrass.X86_64 (countLoop_ok decRbx_ok testRbx_ok)

/-- The parts of the working space the plane's phase writes: the doubling's, the `e`s' slot and the states'. -/
def zQ : List (Nat × Nat) := zP ++ [(2240, 256), (4096, 4096)]

def parQ : Par := { parC with zs := zQ }

theorem parL_Q : ParL parQ := ⟨by decide +kernel, rfl, fun _ _ => rfl⟩

theorem ctxP_of {s : State} (hc : Ctx parQ s) : Ctx parP s := Ctx.zs (P := parQ) (zs := zP) (by decide) (by decide) hc

theorem vsQ_of {s₀ s : State} (h : VsL parP s₀ s) : VsL parQ s₀ s := VsL.mono (P := parQ) (zs := zP) (by decide) h

/-- Elements, in states with the same vectors, memory and `rdi`. -/
theorem holdsS_vk {m n U : Nat} [NeZero m] {s t : State} (hv : ∀ r k, (envOf t).v r k = (envOf s).v r k) (hm : t.mem = s.mem)
    (hd : t.gpr .rdi = s.gpr .rdi) {K : List EntS} {x : Nat → Fin m} (h : HoldsS U 0 n s K x) : HoldsS U 0 n t K x := by
  have e (q k : Nat) : pl 0 t q k = pl 0 s q k := by
    by_cases hq : q < 32
    · rw [pl_reg 0 t hq, pl_reg 0 s hq, hv]
    · rw [pl_slot rfl (by omega), pl_slot rfl (by omega), hm, hd]
  intro i hi
  have h' := h i hi
  exact ⟨fun j hj => by rw [e]; exact h'.bd j hj, by simp only [e]; exact h'.val⟩

/-- Elements in slots apart from the doubling's stores. -/
theorem keepS {m : Nat} [NeZero m] {s₀ s : State} (v : VsL parP s₀ s) {Sv : List EntS} (hS : ∀ a ∈ Sv, Slot 0 8 zP a.ent)
    {sv : Nat → Fin m} (h : HoldsS U 0 8 s₀ Sv sv) : HoldsS U 0 8 s Sv sv :=
  HoldsS.keepL (P := parC) (zs := zP) v hS h

/-- Scalar code that keeps all but `rbx` keeps the context. -/
theorem ctx_keeps {s t : State} (hc : Ctx parQ s) (k : Keeps [.rbx] s t) : Ctx parQ t :=
  ctx_of_cst (fun _ => rfl) hc (k.1 _ (by decide)) (k.1 _ (by decide)) k.2.2.1 k.2.2.2 fun _ _ => by rw [k.2.1]

/-- `k` doublings. -/
def PS.dbls {m : Nat} [NeZero m] (S : PS m) : Nat → PS m
  | 0 => S
  | k + 1 => (S.dbls k).dbl

/-- One doubling. -/
theorem dbl_ok {S : PS Spec.P384.p} {s₀ : State} (hc : Ctx parP s₀) (hk : KOk kFix s₀) (hH : HoldsS U 0 8 s₀ ptK (psV S)) :
    WP isa dblP.inlineAll s₀ fun s => VsL parP s₀ s ∧ Ctx parP s ∧ KOk kFix s ∧ HoldsS U 0 8 s ptK (psV S.dbl) := by
  rw [dblCode_eq]
  exact run_okL parL_P (by decide) (by decide) prodsP dbl_run hc hk hH fun i hi => dblX S i hi

/-- One doubling, keeping other elements in slots. -/
theorem dbl_okF {S : PS Spec.P384.p} {s₀ : State} {Sv : List EntS} (hS : ∀ a ∈ Sv, Slot 0 8 zP a.ent) {sv : Nat → Fin Spec.P384.p}
    (hc : Ctx parQ s₀) (hk : KOk kFix s₀) (hH : HoldsS U 0 8 s₀ ptK (psV S)) (hV : HoldsS U 0 8 s₀ Sv sv) :
    WP isa dblP.inlineAll s₀ fun s => VsL parQ s₀ s ∧ Ctx parQ s ∧ KOk kFix s ∧ HoldsS U 0 8 s ptK (psV S.dbl) ∧
      HoldsS U 0 8 s Sv sv :=
  WP.mono (dbl_ok (ctxP_of hc) hk hH) fun _ ⟨v, _, k, H⟩ => ⟨vsQ_of v, Ctx.vsL parL_Q hc (vsQ_of v), k, H, keepS v hS hV⟩

/-- What the loop keeps: the context, the memory outside `zQ`, and every general register but `rbx`. -/
structure LoopK (s₀ s : State) : Prop where
  ctx : Ctx parQ s
  kk : KOk kFix s
  mem : Unch (s₀.gpr .rdi) zQ s₀.mem s.mem
  gpr : ∀ r, scr r = false → r ≠ .rbx → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

theorem LoopK.of_vs {s₀ s : State} (hc : Ctx parQ s) (hk : KOk kFix s) (v : VsL parQ s₀ s) : LoopK s₀ s :=
  ⟨hc, hk, v.mem, fun r h _ => v.gpr r h, v.rd, v.wr⟩

theorem LoopK.trans {s₀ s₁ s₂ : State} (h : LoopK s₀ s₁) (h' : LoopK s₁ s₂) : LoopK s₀ s₂ := by
  have hd : s₁.gpr .rdi = s₀.gpr .rdi := h.gpr _ rfl (by decide)
  refine ⟨h'.ctx, h'.kk, fun x hx => ?_, fun r hs hr => by rw [h'.gpr r hs hr, h.gpr r hs hr], by rw [h'.rd, h.rd],
    by rw [h'.wr, h.wr]⟩
  rw [h'.mem x (by rw [hd]; exact hx), h.mem x hx]

/-- The count of the loop. -/
theorem decTest_ok (s : State) {j : Nat} (hj : 1 ≤ j) (hj' : j < 2 ^ 32) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.block [.alu .sub .rbx (.imm 1), .alu .test .rbx (.reg .rbx)]) s fun t =>
      (t.gpr .rbx = BitVec.ofNat 64 (j - 1) ∧ t.zf = some (decide (j - 1 = 0)) ∧ Keeps [.rbx] s t) ∧
        ∀ r k, (envOf t).v r k = (envOf s).v r k := by
  refine vk rfl ?_
  rw [show ([.alu .sub .rbx (.imm 1), .alu .test .rbx (.reg .rbx)] : List Instr) =
    [.alu .sub .rbx (.imm 1)] ++ [.alu .test .rbx (.reg .rbx)] from rfl, WP.block_append_iff]
  refine WP.mono (decRbx_ok s hj (by omega) hb) fun t₁ ⟨hb₁, k₁⟩ => ?_
  refine WP.mono (testRbx_ok t₁ (j := j - 1) (by omega) hb₁) fun t ⟨hz, k⟩ => ?_
  exact ⟨by rw [k.1 _ (by simp)]; exact hb₁, hz, k₁.trans (k.mono (by simp))⟩

/-- `n` doublings, keeping other elements in slots. -/
theorem dblLoop_ok {n : Nat} (hn : 1 ≤ n) (hn' : n < 2 ^ 31) {S : PS Spec.P384.p} {s₀ : State} {Sv : List EntS}
    (hS : ∀ a ∈ Sv, Slot 0 8 zP a.ent) {sv : Nat → Fin Spec.P384.p} (hc : Ctx parQ s₀) (hk : KOk kFix s₀)
    (hH : HoldsS U 0 8 s₀ ptK (psV S)) (hV : HoldsS U 0 8 s₀ Sv sv) :
    WP isa (dblLoop n).inlineAll s₀ fun s => LoopK s₀ s ∧ HoldsS U 0 8 s ptK (psV (S.dbls n)) ∧ HoldsS U 0 8 s Sv sv := by
  show WP isa (.seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 n))])
    (.loop (.seq dblP.inlineAll (.block [.alu .sub .rbx (.imm 1), .alu .test .rbx (.reg .rbx)])) .ne)) s₀ _
  refine WP.seq (WP.mono (WP.kregAlu rfl (vk rfl (movRbx_ok s₀ _))) fun s₁ ⟨⟨⟨hb₁, k₁⟩, v₁⟩, kr₁⟩ => ?_)
  let Inv (j : Nat) (s : State) : Prop :=
    LoopK s₀ s ∧ HoldsS U 0 8 s ptK (psV (S.dbls (n - j))) ∧ HoldsS U 0 8 s Sv sv ∧ s.gpr .rbx = BitVec.ofNat 64 j
  refine countLoop_ok (Inv := Inv) (fun j s hj hjn ⟨L, H, V, hb⟩ => ?_) (fun s ⟨L, H, V, _⟩ => ⟨L, H, V⟩) hn ?_
  · refine WP.seq (WP.mono (dbl_okF hS L.ctx L.kk H V) fun s' ⟨v', c', k', H', V'⟩ => ?_)
    have hb' : s'.gpr .rbx = BitVec.ofNat 64 j := by rw [v'.gpr _ rfl]; exact hb
    have hk : ∀ {t : State}, Keeps [.rbx] s' t → t.kreg = s'.kreg → LoopK s' t := fun k kr =>
      ⟨ctx_keeps c' k, KOk.kreg k' kr, fun x _ => by rw [k.2.1], fun r _ hr => k.1 r (by simpa using hr), k.2.2.1, k.2.2.2⟩
    refine WP.mono (WP.kregAlu rfl (decTest_ok s' hj (by omega) hb')) fun t ⟨⟨⟨hbt, hz, k⟩, vt⟩, kr⟩ =>
      ⟨⟨L.trans ((LoopK.of_vs c' k' v').trans (hk k kr)), ?_, holdsS_vk vt k.2.1 (k.1 _ (by decide)) V', hbt⟩, hz⟩
    rw [show n - (j - 1) = (n - j) + 1 by omega]
    exact holdsS_vk vt k.2.1 (k.1 _ (by decide)) H'
  · refine ⟨⟨ctx_keeps hc k₁, KOk.kreg hk kr₁, fun x _ => by rw [k₁.2.1], fun r _ hr => k₁.1 r (by simpa using hr), k₁.2.2.1,
      k₁.2.2.2⟩, ?_,
      holdsS_vk v₁ k₁.2.1 (k₁.1 _ (by decide)) hV, ?_⟩
    · rw [Nat.sub_self]; exact holdsS_vk v₁ k₁.2.1 (k₁.1 _ (by decide)) hH
    · rw [hb₁]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

end Loop

/-! ## The parts' states -/

section Parts
open VG.Impl.Fe48.X86_64.Lanes (OutV)

/-- Each element kept, at its index. -/
def idOuts (K : List EntS) : List Out := (List.range K.length).map fun i => ⟨(K.getD i .zero).b, (K.getD i .zero).k, [⟨i, 1, false⟩]⟩

theorem idOuts_length (K : List EntS) : (idOuts K).length = K.length := by simp [idOuts]

theorem outX_idOuts {m : Nat} [NeZero m] (x : Nat → Fin m) (K : List EntS) (nw : List Out) (i : Nat) :
    outX x (idOuts K ++ nw) i = if i < K.length then x i else outX x nw (i - K.length) := by
  unfold outX
  by_cases h : i < K.length
  · simp only [h, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [idOuts_length]; exact h)]
    simp [idOuts, List.getElem?_map, List.getElem?_range h, evF, fin1, Fin.one_mul]
  · simp only [h, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [idOuts_length]; omega), idOuts_length,
      ← List.getD_eq_getElem?_getD]

/-- The state's four lanes at `p`. -/
def stK (p : Nat) : List EntS := (List.range 4).map fun k => ⟨p, k, 1, 0⟩
def aO (p : Nat) : List Out := (List.range 4).map fun k => ⟨p, k, [⟨k, 1, false⟩]⟩
/-- `e` of the state in lane `j` of the slot at `pE`. -/
def eK (j : Nat) : EntS := ⟨pE, j, 9, -5⟩
def eO (j : Nat) : Out := ⟨pE, j, [⟨3, 1, false⟩, ⟨0, 1, true⟩, ⟨2, 1, true⟩, ⟨4, 1, false⟩]⟩

theorem outX_aO {m : Nat} [NeZero m] (x : Nat → Fin m) (p : Nat) : ∀ i < 4, outX x (aO p) i = x i := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    simp [outX, aO, List.range, List.range.loop, evF, fin1, Fin.one_mul]

/-- Part `j`'s blocks, from the elements `pre` kept before it. -/
def blkA (j : Nat) (pre : List EntS) : BlkL := .gen (idOuts (ptK ++ pre) ++ aO (pA j)) [0] [⟨pA j, idLanes 0⟩]
def blkE (j : Nat) (pre : List EntS) : BlkL :=
  .gen (idOuts (ptK ++ (pre ++ stK (pA j))) ++ [eO j]) (if j = 0 then [0, pB] else [0, pB, pE]) [⟨pE, eLanes j⟩]
def blkQ (j : Nat) (pre : List EntS) : BlkL :=
  .gen (idOuts (ptK ++ (pre ++ stK (pA j) ++ [eK j])) ++ aO (pQ j)) [0] [⟨pQ j, idLanes 0⟩]

/-- What part `j` stores. -/
def svK (j : Nat) : List EntS := stK (pA j) ++ [eK j] ++ stK (pQ j)

/-- The checks of part `j`'s blocks. -/
structure PartOk (j : Nat) (pre : List EntS) : Prop where
  a : RunL parQ 8 7 14 0 16 zN (ptK ++ pre) [blkA j pre] (ptK ++ (pre ++ stK (pA j)))
  e : RunL parQ 8 7 14 0 16 zN (ptK ++ (pre ++ stK (pA j))) [blkE j pre] (ptK ++ (pre ++ stK (pA j) ++ [eK j]))
  q : RunL parQ 8 7 14 0 16 zN (ptK ++ (pre ++ stK (pA j) ++ [eK j])) [blkQ j pre]
    (ptK ++ (pre ++ stK (pA j) ++ [eK j] ++ stK (pQ j)))
  slot : ∀ a ∈ pre ++ svK j, Slot 0 8 zP a.ent

noncomputable instance (j : Nat) (pre : List EntS) : Decidable (PartOk j pre) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

/-- Values of a list and then another. -/
def cat {m : Nat} (L : Nat) (f g : Nat → Fin m) (i : Nat) : Fin m := if i < L then f i else g (i - L)

theorem holdsS_cat {s : State} {K K' : List EntS} {x y : Nat → Fin Spec.P384.p} (h : HoldsS U 0 8 s K x)
    (h' : HoldsS U 0 8 s K' y) : HoldsS U 0 8 s (K ++ K') (cat K.length x y) := h.mk h'

theorem holdsS_uncat {s : State} {K K' : List EntS} {x y : Nat → Fin Spec.P384.p} (h : HoldsS U 0 8 s (K ++ K') (cat K.length x y)) :
    HoldsS U 0 8 s K x ∧ HoldsS U 0 8 s K' y := by
  obtain ⟨h1, h2⟩ := h.app
  exact ⟨h1.congr fun i hi => by simp only [cat, hi, ↓reduceIte], h2.congr fun i _ => by
    simp only [cat, show ¬(K.length + i < K.length) by omega, ↓reduceIte, Nat.add_sub_cancel_left]⟩

theorem ptK_length : ptK.length = 8 := rfl

/-! ## The plane's phase -/

theorem PS.dbls_add {m : Nat} [NeZero m] (S : PS m) (a : Nat) : ∀ b, (S.dbls a).dbls b = S.dbls (a + b)
  | 0 => rfl
  | b + 1 => by rw [PS.dbls, PS.dbls_add S a b]; rfl

theorem holdsS_nil {s : State} {x : Nat → Fin Spec.P384.p} : HoldsS U 0 8 s [] x := fun _ h => absurd h (Nat.not_lt_zero _)

end Parts

end VG.Proof.Fe48.X86_64.P384Plane
