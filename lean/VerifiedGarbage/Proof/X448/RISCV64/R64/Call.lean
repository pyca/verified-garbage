module

import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Impl.X448.RISCV64.R64
public import VerifiedGarbage.Proof.X25519.RISCV64.Field
public import VerifiedGarbage.Proof.X25519.RISCV64.Instr
import VerifiedGarbage.Proof.Framework.RISCV64.Call
public import VerifiedGarbage.Proof.Framework.RISCV64.Inline
import VerifiedGarbage.Proof.Framework.Offset

/-!
# X448 on RISC-V, 64-bit limbs: the shared product and square

The functions `vg_x448_mul` and `vg_x448_square` are the code of `mul` with
its operands' offsets taken from cursors (`exec_pointMul`,
`exec_pointSquare`), so a call site `mulC o x y` does what `mul o x y` does
from a state that differs only in the registers a call and its two arguments
write (`mulC_wp`).
-/

@[expose] public section

namespace VG.Proof.X448.RISCV64.R64

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.X448.RISCV64.R64 VG.Proof.X25519 VG.Proof.X25519.RISCV64

/-- The address of a word of the element at `p`, from a cursor at `p`. -/
private theorem cursorAddr {p off : Nat} (hp : p + 56 ≤ 2048) (hd : off < 56) {r : Reg}
    {s : State} (h : s.gpr r = s.gpr .a3 + BitVec.ofNat 64 p) (bytes : Nat) :
    addr s bytes r off = addr s bytes .a3 (p + off) := by
  have e : s.gpr r + BitVec.ofNat 64 off = s.gpr .a3 + BitVec.ofNat 64 (p + off) := by
    rw [h, BitVec.ofNat_add, BitVec.add_assoc]
  simp [addr, show off < 2048 by omega, show p + off < 2048 by omega, e]

/-- Code whose instructions each do what one of `f` does while the registers
`rs` keep their values, which `f`'s instructions do not write, runs as `f`'s. -/
private theorem wp_as {g f : Instr → Instr} {rs : List Reg} {P : State → Prop}
    (hP : ∀ {s t : State}, (∀ r ∈ rs, t.gpr r = s.gpr r) → P s → P t)
    (eq : ∀ {s : State}, P s → ∀ i, exec (g i) s = exec (f i) s) (is : List Instr)
    (keep : ∀ i ∈ is, ∀ r ∈ rs, dstOf (f i) ≠ some r) {s : State} {Q : State → Prop} (h : P s)
    (wp : WP isa (.block (is.map f)) s Q) :
    WP isa (.block (is.map g)) s fun t => (∀ r ∈ rs, t.gpr r = s.gpr r) ∧ Q t := by
  induction is generalizing s with
  | nil => exact WP.block_nil ⟨fun _ _ => rfl, WP.block_nil_iff.mp wp⟩
  | cons i is ih =>
    obtain ⟨t, step, rest⟩ := WP.block_cons_iff.mp wp
    have k : ∀ r ∈ rs, t.gpr r = s.gpr r := fun r hr => exec_gpr (keep i List.mem_cons_self r hr) step
    refine WP.block_cons_iff.mpr ⟨t, (eq h i).trans step, ?_⟩
    exact WP.mono (ih (fun j hj => keep j (List.mem_cons_of_mem _ hj)) (hP k h) rest)
      fun u ⟨ku, hu⟩ => ⟨fun r hr => (ku r hr).trans (k r hr), hu⟩

/-! ## The product -/

/-- The offsets of the pointer-relative product at fixed slots. -/
private def placeMul (x y : Nat) : Instr → Instr
  | .load width rd .a3 off =>
    .load width rd .a3 (if off < 56 then x + off else if off < 112 then y + (off - 56) else off)
  | instr => instr

private theorem exec_pointMul {x y : Nat} (hx : x + 56 ≤ 2048) (hy : y + 56 ≤ 2048) {s : State}
    (h2 : s.gpr .t2 = s.gpr .a3 + BitVec.ofNat 64 x) (h1 : s.gpr .t1 = s.gpr .a3 + BitVec.ofNat 64 y)
    (i : Instr) : exec (pointMul i) s = exec (placeMul x y i) s := by
  cases i with
  | load width rd base off =>
    cases base <;> simp only [pointMul, placeMul]
    by_cases hd : off < 56
    · simp [hd, exec, cursorAddr hx hd h2]
    · by_cases hd' : off < 112
      · simp [hd, hd', exec, cursorAddr hy (show off - 56 < 56 by omega) h1]
      · simp [hd, hd']
  | _ => rfl

private theorem mulPlaced (x y : Nat) :
    (product 0 56 ++ reduceW).map (placeMul x y) = product x y ++ reduceW ∧
    ((product x y ++ reduceW).all fun i => [Reg.t2, .t1, .a3, .ra].all fun r => dstOf i != some r) = true := by
  constructor <;> kernel_rfl

/-! ## The square -/

/-- The offsets of the pointer-relative square at a fixed slot. -/
private def placeSquare (x : Nat) : Instr → Instr
  | .load width rd .a3 off => .load width rd .a3 (if off < 56 then x + off else off)
  | .store width rs .a3 off => .store width rs .a3 (if off < 56 then x + off else off)
  | instr => instr

private theorem exec_pointSquare {x : Nat} (hx : x + 56 ≤ 2048) {s : State}
    (h : s.gpr .t2 = s.gpr .a3 + BitVec.ofNat 64 x) (i : Instr) :
    exec (pointSquare i) s = exec (placeSquare x i) s := by
  cases i with
  | load width rd base off =>
    cases base <;> simp only [pointSquare, placeSquare]
    by_cases hd : off < 56
    · simp [hd, exec, cursorAddr hx hd h]
    · simp [hd]
  | store width rs base off =>
    cases base <;> simp only [pointSquare, placeSquare]
    by_cases hd : off < 56
    · simp [hd, exec, cursorAddr hx hd h]
    · simp [hd]
  | _ => rfl

-- Only the offsets vary. Check the templates and their destinations once with a symbolic base.
private theorem squarePlaced (x : Nat) :
    (square 0 ++ reduceW).map (placeSquare x) = square x ++ reduceW ∧
    ((square x ++ reduceW).all fun i => [Reg.t2, .a3, .ra].all fun r => dstOf i != some r) = true := by
  constructor <;> kernel_rfl

private theorem squareRunPlaced (x : Nat) :
    (square 0 ++ reduce 0).map (placeSquare x) = square x ++ reduce x ∧
    ((square x ++ reduce x).all fun i => [Reg.t2, .a3, .ra].all fun r => dstOf i != some r) = true := by
  constructor <;> kernel_rfl

private theorem wp_square {x : Nat} (hx : x + 56 ≤ 2048) {tmpl code : List Instr}
    (eq : tmpl.map (placeSquare x) = code)
    (keep : (code.all fun i => [Reg.t2, .a3, .ra].all fun r => dstOf i != some r) = true)
    {s : State} {Q : State → Prop} (hp : s.gpr .t2 = s.gpr .a3 + BitVec.ofNat 64 x)
    (wp : WP isa (.block code) s Q) :
    WP isa (.block (tmpl.map pointSquare)) s fun t => t.gpr .ra = s.gpr .ra ∧ Q t := by
  refine WP.mono (wp_as (f := placeSquare x) (rs := [.t2, .a3, .ra])
    (P := fun s => s.gpr .t2 = s.gpr .a3 + BitVec.ofNat 64 x)
    (fun k h => by rw [k .t2 (by simp), k .a3 (by simp), h]) (fun h i => exec_pointSquare hx h i) tmpl
    (fun i hi r hr => ?_) hp (eq ▸ wp)) fun t ⟨k, h⟩ => ⟨k .ra (by simp), h⟩
  have hi' : placeSquare x i ∈ code := eq ▸ List.mem_map.mpr ⟨i, hi, rfl⟩
  simpa using List.all_eq_true.mp (List.all_eq_true.mp keep _ hi') r hr

/-- The body of the loop of squarings, with its cursor at `[o]`. -/
theorem wp_squareAt {o : Nat} (ho : o + 56 ≤ 2048)
    {s : State} {Q : State → Prop} (hp : s.gpr .t2 = s.gpr .a3 + BitVec.ofNat 64 o)
    (wp : WP isa (mul o o o) s Q) :
    WP isa (.block ((square 0 ++ reduce 0).map pointSquare)) s Q := by
  refine WP.mono (wp_square ho (squareRunPlaced o).1 (squareRunPlaced o).2 hp (Q := Q) ?_) fun _ h => h.2
  simpa only [mul, ↓reduceIte] using wp

/-! ## The calls -/

/-- What a call and its arguments write. -/
abbrev argWrites : List Reg := .a4 :: .a5 :: linkRegs

/-- `mulC o x y` as `mul o x y`, from the state in its function. -/
theorem mulC_wp {o x y : Nat} (hx : x + 56 ≤ 2048) (hy : y + 56 ≤ 2048) {s : State} {Q : State → Prop}
    (h : ∀ s', Rest argWrites s s' → s'.mem = s.mem → WP isa (mul o x y) s' Q) :
    WP isa (mulC o x y) s Q := by
  have entry : ∀ s1 : State, Rest linkRegs s1 s1.callEntry := fun s1 =>
    ⟨fun r hr => State.callEntry_gpr s1 hr, rfl, rfl, rfl⟩
  -- The call, from the run of its body.
  have call : ∀ {name : String} {body : Prog isa} {s1 : State}, WP isa body s1.callEntry
      (fun t => t.gpr .ra = s1.callEntry.gpr .ra ∧ WP isa (.block (stW o)) t Q) →
      WP isa (.seq (.call name body) (.block (stW o))) s1 Q := by
    rintro name body s1 ⟨_, t, run, ra, rest⟩
    have ret : isa.ret s1.callEntry t = some t := by simp only [isa, VG.RISCV64.ret, ra, ↓reduceIte]
    exact WP.seq ⟨_, t, Exec.call (call_callEntry s1) run ret, rest⟩
  unfold mulC
  split
  · subst y
    refine WP.seq (wp_addi (by omega_using [hx]) fun s1 u1 => WP.block_nil (call ?_))
    refine WP.seq (wp_mv fun s2 u2 => WP.block_nil ?_)
    have r1 := u1.rest (ws := argWrites) (by decide)
    have r2 := ((entry s1).mono (ws' := argWrites) (by decide)).trans (u2.rest (ws := argWrites) (by decide))
    have hp : s2.gpr .t2 = s2.gpr .a3 + BitVec.ofNat 64 x := by
      rw [u2.gpr, (r1.trans r2).gpr .a3 (by decide), State.callEntry_gpr _ (by decide), u1.gpr]
    have main := h s2 (r1.trans r2) (by rw [u2.mem, State.callEntry_mem, u1.mem])
    rw [mul, ite_eq_left rfl, reduce, ← List.append_assoc, WP.block_append_iff] at main
    refine WP.mono (wp_square hx (squarePlaced x).1 (squarePlaced x).2 hp main) fun t ⟨ra, rest⟩ => ⟨?_, rest⟩
    rw [ra, u2.other _ (by decide)]
  · rename_i ne
    refine WP.seq (wp_addi (by omega_using [hx]) fun s1 u1 => wp_addi (by omega_using [hy]) fun s2 u2 =>
      WP.block_nil (call ?_))
    refine WP.seq (wp_mv fun s3 u3 => wp_mv fun s4 u4 => WP.block_nil ?_)
    have r2 := (u1.rest (ws := argWrites) (by decide)).trans (u2.rest (by decide))
    have r4 := ((entry s2).mono (ws' := argWrites) (by decide)).trans
      ((u3.rest (ws := argWrites) (by decide)).trans (u4.rest (by decide)))
    have a3 := (r2.trans r4).gpr .a3 (by decide)
    have h2 : s4.gpr .t2 = s4.gpr .a3 + BitVec.ofNat 64 x := by
      rw [a3, u4.other _ (by decide), u3.gpr, State.callEntry_gpr _ (by decide), u2.other _ (by decide), u1.gpr]
    have h1 : s4.gpr .t1 = s4.gpr .a3 + BitVec.ofNat 64 y := by
      rw [a3, u4.gpr, u3.other _ (by decide), State.callEntry_gpr _ (by decide), u2.gpr, u1.other _ (by decide)]
    have main := h s4 (r2.trans r4) (by rw [u4.mem, u3.mem, State.callEntry_mem, u2.mem, u1.mem])
    rw [mul, ite_eq_right ne, reduce, ← List.append_assoc, WP.block_append_iff] at main
    obtain ⟨eq, keep⟩ := mulPlaced x y
    refine WP.mono (wp_as (f := placeMul x y) (rs := [.t2, .t1, .a3, .ra])
      (P := fun s => s.gpr .t2 = s.gpr .a3 + BitVec.ofNat 64 x ∧ s.gpr .t1 = s.gpr .a3 + BitVec.ofNat 64 y)
      (fun k h => ⟨by rw [k .t2 (by simp), k .a3 (by simp), h.1], by rw [k .t1 (by simp), k .a3 (by simp), h.2]⟩)
      (fun h i => exec_pointMul hx hy h.1 h.2 i) _ (fun i hi r hr => ?_) ⟨h2, h1⟩ (eq ▸ main))
      fun t ⟨k, rest⟩ => ⟨?_, rest⟩
    · have hi' : placeMul x y i ∈ product x y ++ reduceW := eq ▸ List.mem_map.mpr ⟨i, hi, rfl⟩
      simpa using List.all_eq_true.mp (List.all_eq_true.mp keep _ hi') r hr
    · rw [k .ra (by simp), u4.other _ (by decide), u3.other _ (by decide)]

end VG.Proof.X448.RISCV64.R64
