module

-- separate module: the abstract rounds and their kernel checks of the loop body, which edits to the proofs about states do not rebuild
public import VerifiedGarbage.Proof.Sha3.X86_64.Zmm.Rounds
public import VerifiedGarbage.Impl.Sha3.X86_64.Lines
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Lit

/-!
# Keccak-f[1600] on x86-64 with AVX-512, in lines: the rounds, run on terms

What each quadword of `zmm0`–`zmm31` holds while the code of
`Impl/Sha3/X86_64/Lines.lean` runs, as a term (`GL`): a lane as a term
(`Proof.Sha3.Zmm.Val`) in the lanes of the input of a round `g` of the loop's
body (its *generation*: `St g`, whose round constant is `rc g`), a constant,
or a value nothing is known of. The body's three rounds overlap (the next
round's `θ` starts before the last `χ` of a round is done, and a round's `ι`
comes after that), so a term of a lane of round `g`'s output (`spec`, once
its `χ` and, for lane 0, its `ι` are done) is replaced by that lane of
generation `g + 1` (`GL.norm`), in which the next round's terms are written.

`absStep` runs an instruction (`Op`) on the terms of the thirty-two registers
(`AS`), and `absStep_ok` says that it is sound: if the terms hold of a state
(`Models`), the instruction runs, and the terms it gives hold of the state
after it, which differs from the first only in the vector registers (`Keep`).
`absRun_ok` says so of a list of them, as a weakest precondition.
-/

@[expose] public section

namespace VG.Proof.Sha3.X86_64.Lines

open VG VG.X86_64 VG.Impl.Sha3.X86_64.Lines
open VG.Proof.Sha3.Zmm (KState Val spec)
open VG.Proof.Sha3.X86_64.Zmm (ternlog_96' ternlog_d2 qword_xor' qword_chi qword_pair qword_ror' rotateRight_63'
  mod2_lt div2_lt ofNat_toNat_mod zx)
open VG.Spec.Sha3 (Lane)

/-! ## Terms by generation -/

/-- What a quadword holds: a term of generation `g`, a constant, or nothing known. -/
inductive GL
  | val (g : Nat) (v : Val)
  | cst (c : Nat)
  | junk
  deriving DecidableEq

section
variable (St : Nat → KState) (rc : Nat → Lane)

/-- `x` is what `a` says, for the lanes `St g` of generation `g` and its round constant `rc g`. -/
def GL.Den : GL → BitVec 64 → Prop
  | .val g v, x => x = v.den (St g) (rc g)
  | .cst c, x => x = BitVec.ofNat 64 c
  | .junk, _ => True

end

/-- The XOR of two quadwords. -/
def GL.xor : GL → GL → GL
  | .val g v, .val h w => if g = h then .val g (v.xor w) else .junk
  | .val g v, .cst c => if c = 0 then .val g v else .junk
  | .cst c, .val g w => if c = 0 then .val g w else .junk
  | _, _ => .junk

/-- A quadword rotated left by `k`. -/
def GL.rot (k : Nat) : GL → GL
  | .val g v => if v.rc then .junk else .val g (v.rot k)
  | _ => .junk

/-- `x ⊕ (¬y ∧ z)`. -/
def GL.chi : GL → GL → GL → GL
  | .val g x, .val h y, .val l z =>
    if g = h ∧ g = l then (match Val.chi x y z with | some v => .val g v | none => .junk) else .junk
  | _, _, _ => .junk

/-- The lane `i` of a round's output whose term is `v`, searching lanes
`n - 1` down to 0. -/
def findSpec (v : Val) : Nat → Option Nat
  | 0 => none
  | n + 1 => if spec ((n : Nat) % 5) (n / 5) = v then some n else findSpec v n

theorem findSpec_some {v : Val} : ∀ {n i : Nat}, findSpec v n = some i → i < n ∧ spec (i % 5) (i / 5) = v
  | 0, _, h => by cases h
  | n + 1, i, h => by
    simp only [findSpec] at h
    split at h
    · cases h; exact ⟨Nat.lt_succ_self _, ‹_›⟩
    · obtain ⟨h1, h2⟩ := findSpec_some h; exact ⟨Nat.lt_succ_of_lt h1, h2⟩

/-- Lane `i` of generation `g + 1`, or the term `v` of generation `g`. -/
def GL.next (g : Nat) (v : Val) : Option Nat → GL
  | some i => .val (g + 1) ⟨Forms.atom i, [], false⟩
  | none => .val g v

/-- A term of generation `g` that is lane `i` of its round's output is lane
`i` of generation `g + 1`. -/
def GL.norm : GL → GL
  | .val g v => .next g v (findSpec v 25)
  | x => x

/-- `vpternlogq` of quadwords of `d`, `a` and `b` (the destination and the
two sources), with the immediates the rounds use: a `χ` is normalized. -/
def GL.tern (imm : BitVec 8) (d a b : GL) : GL :=
  if imm = 0x96 then (d.xor a).xor b
  else if imm = 0xd2 then (GL.chi d a b).norm
  else .junk

section
variable {St : Nat → KState} {rc : Nat → Lane}

theorem GL.den_xor {a b : GL} {x y : BitVec 64} (ha : a.Den St rc x) (hb : b.Den St rc y) :
    (a.xor b).Den St rc (x ^^^ y) := by
  cases a <;> cases b <;> simp only [GL.xor] <;> try trivial
  · split
    · next h => subst h; simp only [GL.Den] at *; rw [ha, hb, Val.den_xor]
    · trivial
  · split
    · next h => simp only [GL.Den] at *; rw [ha, hb, h]; exact BitVec.xor_zero
    · trivial
  · split
    · next h => simp only [GL.Den] at *; rw [ha, hb, h]; exact BitVec.zero_xor
    · trivial

theorem GL.den_rot {a : GL} {x : BitVec 64} (k : Nat) (ha : a.Den St rc x) :
    (a.rot k).Den St rc (x.rotateLeft k) := by
  cases a <;> simp only [GL.rot] <;> try trivial
  rename_i g v
  cases h : v.rc
  · simp only [Bool.false_eq_true, ite_false, GL.Den] at *; rw [ha, Val.den_rot _ _ k h]
  · trivial

theorem GL.den_chi {a b c : GL} {x y z : BitVec 64} (ha : a.Den St rc x) (hb : b.Den St rc y)
    (hc : c.Den St rc z) : (GL.chi a b c).Den St rc (x ^^^ ((y ^^^ 0xffffffffffffffff) &&& z)) := by
  cases a <;> cases b <;> cases c <;> simp only [GL.chi] <;> try trivial
  split
  · rename_i hg; obtain ⟨rfl, rfl⟩ := hg
    split
    · rename_i h; simp only [GL.Den] at *; rw [ha, hb, hc, Val.den_chi _ _ h]
    · trivial
  · trivial

/-- The generations follow the rounds. -/
def Gens (St : Nat → KState) (rc : Nat → Lane) : Prop := ∀ g, St (g + 1) = Proof.Sha3.outState (St g) (rc g)

theorem GL.den_norm (hG : Gens St rc) {a : GL} {x : BitVec 64} (ha : a.Den St rc x) : a.norm.Den St rc x := by
  cases a with
  | val g v =>
    have hn : ∀ i, findSpec v 25 = some i → i < 25 ∧ spec (i % 5) (i / 5) = v := fun i => findSpec_some
    show (GL.next g v (findSpec v 25)).Den St rc x
    generalize findSpec v 25 = o at hn ⊢
    rcases o with _ | i
    · exact ha
    · obtain ⟨hi, hs⟩ := hn i rfl
      show x = Val.den (St (g + 1)) (rc (g + 1)) ⟨Forms.atom i, [], false⟩
      rw [show x = Val.den (St g) (rc g) v from ha, ← hs,
        Proof.Sha3.Zmm.spec_den _ _ (Nat.mod_lt _ (by decide)) (by omega_using [hi])]
      simp only [Val.den, Proof.Sha3.Zmm.linD_atom, Proof.Sha3.Zmm.andsD, Bool.cond_false,
        Proof.Sha3.Zmm.xz, hG g, Proof.Sha3.getElem!_eq _ hi, Proof.Sha3.outState, Vector.getElem_ofFn]
  | cst c => exact ha
  | junk => trivial

theorem GL.den_tern (hG : Gens St rc) {d a b : GL} {x y z : BitVec 128} {i : Nat} (hi : i < 2) (imm : BitVec 8)
    (hd : d.Den St rc (qword x i)) (ha : a.Den St rc (qword y i)) (hb : b.Den St rc (qword z i)) :
    (GL.tern imm d a b).Den St rc (qword (ternlog x y z imm) i) := by
  simp only [GL.tern]
  split
  · subst_vars; rw [ternlog_96', qword_xor', qword_xor']; exact GL.den_xor (GL.den_xor hd ha) hb
  split
  · subst_vars; rw [ternlog_d2, qword_chi _ _ _ hi]; exact GL.den_norm hG (GL.den_chi hd ha hb)
  trivial

end

/-! ## The thirty-two registers -/

theorem vr_inj : ∀ a < 32, ∀ b < 32, vr a = vr b → a = b := by decide

/-- The terms of the eight quadwords of each of `zmm0`–`zmm31`. -/
abbrev AS := List (List GL)

/-- Quadword `j` of register `r`. -/
def AS.get (a : AS) (r j : Nat) : GL := (a.getD r []).getD j .junk

/-- Eight quadwords. -/
def lanes (f : Nat → GL) : List GL := [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7]

theorem lanes_get (f : Nat → GL) {j : Nat} (hj : j < 8) : (lanes f).getD j .junk = f j := by
  rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem AS.get_set (a : AS) {d : Nat} (hd : d < a.length) (l : List GL) (r j : Nat) :
    AS.get (a.set d l) r j = if r = d then l.getD j .junk else a.get r j := by
  simp only [AS.get, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : r = d
  · subst h; simp [hd]
  · simp [Ne.symm h, h]

/-- The terms of `a` hold of `s`: `a` has the thirty-two registers, and each
quadword of each holds what `a` says. -/
def Models (St : Nat → KState) (rc : Nat → Lane) (a : AS) (s : State) : Prop :=
  a.length = 32 ∧ ∀ r < 32, ∀ j < 8, (a.get r j).Den St rc (s.vzqword (vr r) j)

/-- What the rounds keep. -/
structure Keep (s s' : State) : Prop where
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  syms : s'.syms = s.syms
  kreg : s'.kreg = s.kreg
  mxcsr : s'.mxcsr = s.mxcsr

theorem Keep.refl (s : State) : Keep s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Keep.trans {s₁ s₂ s₃ : State} (h₁ : Keep s₁ s₂) (h₂ : Keep s₂ s₃) : Keep s₁ s₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2, h₂.3.trans h₁.3, h₂.4.trans h₁.4, h₂.5.trans h₁.5, h₂.6.trans h₁.6,
    h₂.7.trans h₁.7⟩

theorem Keep.setVz (s : State) (d : VReg) (a b c e : BitVec 128) : Keep s (s.setVz d a b c e) := by
  cases d <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- What an instruction that writes `zmm d` keeps. -/
structure Step (d : Nat) (s s' : State) : Prop extends Keep s s' where
  vz : ∀ v, v ≠ vr d → ∀ i < 4, s'.vz v i = s.vz v i

theorem Step.setVz (s : State) (d : Nat) (L : Nat → BitVec 128) :
    Step d s (s.setVz (vr d) (L 0) (L 1) (L 2) (L 3)) :=
  ⟨Keep.setVz _ _ _ _ _ _, fun v hv i hi => by rw [vz_setVz _ _ _ L hi, ite_eq_right hv]⟩

/-- The register an instruction writes. -/
def opDst : Op → Nat
  | .perm d .. | .perm2 d .. | .rolv d .. | .rol1 d .. | .tern d .. | .xor d .. | .mov d .. | .blend d .. | .ldc d ..
  | .iota d .. => d

/-- Quadword `j` of `zmm r` after a write of lanes `f` to `zmm d`. -/
theorem vzqword_setVz (s : State) (d r : VReg) (f : Nat → BitVec 128) {j : Nat} (hj : j < 8) :
    (s.setVz d (f 0) (f 1) (f 2) (f 3)).vzqword r j = if r = d then qword (f (j / 2)) (j % 2) else s.vzqword r j := by
  simp only [State.vzqword, zqwordOf, vz_setVz _ _ _ f (div2_lt hj)]
  split <;> rfl

section
variable {St : Nat → KState} {rc : Nat → Lane}

/-- A write of lanes `f` to register `d`, whose quadwords `L` says. -/
theorem Models.setVz {a : AS} {s : State} (hm : Models St rc a s) {d : Nat} (hd : d < 32)
    (f : Nat → BitVec 128) (L : Nat → GL) (hL : ∀ j < 8, (L j).Den St rc (qword (f (j / 2)) (j % 2))) :
    Models St rc (a.set d (lanes L)) (s.setVz (vr d) (f 0) (f 1) (f 2) (f 3)) := by
  refine ⟨by rw [List.length_set, hm.1], fun r hr j hj => ?_⟩
  rw [AS.get_set a (by rw [hm.1]; exact hd), vzqword_setVz _ _ _ _ hj]
  by_cases h : r = d
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, lanes_get _ hj]; exact hL j hj
  · rw [ite_eq_right h, ite_eq_right (fun e => h (vr_inj r hr d hd e))]; exact hm.2 r hr j hj

theorem Models.get {a : AS} {s : State} (hm : Models St rc a s) {r j : Nat} (hr : r < 32) (hj : j < 8) :
    (a.get r j).Den St rc (s.vzqword (vr r) j) := hm.2 r hr j hj

theorem Models.keep {a : AS} {s s' : State} (hm : Models St rc a s) (h : ∀ r, s'.vz r = s.vz r) :
    Models St rc a s' := by
  refine ⟨hm.1, fun r hr j hj => ?_⟩
  simp only [State.vzqword, h]
  exact hm.2 r hr j hj

end

/-! ## The instructions -/

/-- What the vector quadword index `c` selects from `f`, of eight. -/
def GL.idx (c : GL) (f : Nat → GL) : GL :=
  match c with
  | .cst c => f (c % 8)
  | _ => .junk

/-- What `vpermi2q` with the index `c` selects, from `f` (indices 0–7) and `g` (8–15). -/
def GL.idx2 (c : GL) (f g : Nat → GL) : GL :=
  match c with
  | .cst c => if c % 16 < 8 then f (c % 16) else g (c % 16 - 8)
  | _ => .junk

/-- What a rotation by the count `c` gives. -/
def GL.rotBy (c : GL) (x : GL) : GL :=
  match c with
  | .cst c => x.rot (c % 64)
  | _ => .junk

/-- The bits of the masks of the blends, in `k2`–`k5`. -/
def maskOf (k : Nat) : Nat :=
  match k with
  | 2 => 8 | 3 => 18 | 4 => 4 | 5 => 16 | _ => 0

/-- The masks are in `k2`–`k5`. -/
def MasksIn (s : State) : Prop := ∀ k, 2 ≤ k → k < 6 → s.kreg (kr k) = BitVec.ofNat 64 (maskOf k)

/-- The round constant of round `j` of the body, and zeros. -/
def rcLanes (j : Nat) : List GL := lanes fun q => if q = 0 then .val j ⟨0, [], true⟩ else .cst 0

/-- Constant vector `k` of the table, and the first words of the next. -/
def cLanes (k : Nat) : List GL := lanes fun j => .cst (tbl.getD (5 * k + j) 0).toNat

/-- An instruction, on the terms `a`: `none` if it writes a register beyond
the thirty-two, uses a mask other than those of `k2`–`k5`, or loads a constant
beyond the table. -/
def absStep (op : Op) (a : AS) : Option AS :=
  match op with
  | .perm d i s => if d < 32 then some (a.set d (lanes fun j => (a.get i j).idx (a.get s))) else none
  | .perm2 d x y =>
    if d < 32 then some (a.set d (lanes fun j => (a.get d j).idx2 (a.get x) (a.get y))) else none
  | .rolv d s k =>
    if d < 32 ∧ k < 2 ^ 32 ∧ 5 * k + 8 ≤ tbl.length then
      some (a.set d (lanes fun j => (GL.cst (tbl.getD (5 * k + j) 0).toNat).rotBy (a.get s j)))
    else none
  | .rol1 d s => if d < 32 then some (a.set d (lanes fun j => (a.get s j).rot 1)) else none
  | .tern d x y imm =>
    if d < 32 then some (a.set d (lanes fun j => GL.tern imm (a.get d j) (a.get x j) (a.get y j))) else none
  | .xor d x y => if d < 32 then some (a.set d (lanes fun j => (a.get x j).xor (a.get y j))) else none
  | .mov d s => if d < 32 then some (a.set d (lanes fun j => a.get s j)) else none
  | .blend d k x y =>
    if d < 32 ∧ 2 ≤ k ∧ k < 6 then
      some (a.set d (lanes fun j => if (maskOf k).testBit j then a.get y j else a.get x j))
    else none
  | .ldc d k => if d < 32 ∧ k < 2 ^ 32 ∧ 5 * k + 8 ≤ tbl.length then some (a.set d (cLanes k)) else none
  | .iota d j => if d < 32 ∧ j < 3 then some (a.set d (lanes fun q => ((a.get d q).xor ((rcLanes j).getD q .junk)).norm))
      else none

/-- A list of them. -/
def absRun : List Op → AS → Option AS
  | [], a => some a
  | op :: ops, a => (absStep op a).bind (absRun ops)

/-! ## Quadwords of the instructions' results -/

theorem tblZ_qword (ws : List (BitVec 64)) (o : Nat) {j : Nat} (hj : j < 8) :
    qword ((tblZ ws o).extractLsb' (128 * (j / 2)) 128) (j % 2) = ws.getD (o + j) 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have e : 128 * (j / 2) + 64 * (j % 2) = 64 * j := by omega
  simp only [qword, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
    show 64 * (j % 2) + b < 128 by omega, ← Nat.add_assoc, e]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp (disch := omega) [tblZ, List.range, List.range.loop, List.foldl, hb] <;>
  simp (disch := omega) only [decide_eq_true, decide_eq_false, Bool.not_true, Bool.not_false, Bool.false_and,
    Bool.true_and, Bool.or_false]

theorem qword_maskLane (m : BitVec 64) (u w : BitVec 128) {i q : Nat} (hi : i < 4) (hq : q < 2) :
    qword (maskLane 8 m u w i) q = if m.getLsbD (2 * i + q) then qword u q else qword w q := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have e1 : (16 * i + (64 * q + b) / 8) / 8 = 2 * i + q := by omega
  have e2 : 64 * q + b = 8 * ((64 * q + b) / 8) + (64 * q + b) % 8 := by omega
  simp only [qword, maskLane, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
  rw [e2, getLsbD_ofBytes _ (show (64 * q + b) / 8 < 16 by omega) (Nat.mod_lt _ (by decide)), e1]
  split <;> simp only [byte, BitVec.getLsbD_extractLsb', Nat.mod_lt _ (show 8 > 0 by decide),
    decide_true, Bool.true_and, ← e2, hb]

theorem qword_rolv (x c : BitVec 128) {q : Nat} (hq : q < 2) :
    qword (rolvQwords x c) q = (qword x q).rotateLeft ((qword c q).toNat % 64) := by
  rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;>
    simp only [rolvQwords, Proof.Sha3.X86_64.Zmm.qword_app0', Proof.Sha3.X86_64.Zmm.qword_app1']

theorem qword_qwordLane (g : Nat → BitVec 64) (j : Nat) : qword (qwordLane g (j / 2)) (j % 2) = g j :=
  qword_pair g j

/-- An instruction with a table of constants as its memory source, `o` words
into the table. -/
theorem exec_tbl {op : EMemOp} {d : VReg} {m : MemOp} {name : String} {ws : List (BitVec 64)} {s : State}
    {o : Nat} (hb : s.gpr m.base = s.syms name) (ho : (s.ea m - s.gpr m.base).toNat = 8 * o)
    (hl : o + 8 ≤ ws.length) (hby : op.bytes = 64) (hal : op.align = 1) :
    exec (.ememTbl op d m name ws) s = some (s.setVz d (op.lane s d (tblZ ws o) 0) (op.lane s d (tblZ ws o) 1)
      (op.lane s d (tblZ ws o) 2) (op.lane s d (tblZ ws o) 3)) := by
  simp only [reduceExec]
  rw [ho, hby, hal]
  simp only [hb, show 8 * o % 8 = 0 by omega_using [], show 8 * o / 8 = o by omega_using [], Nat.reduceMul,
    Nat.reduceAdd, Nat.reduceDiv, hl, Nat.mod_one, and_self, ite_true, BitVec.setWidth_eq]

/-- The offset of `[r8 + c]` from the table, for `r8` at the table. -/
theorem off_disp (s : State) (c : Nat) (hc : c < 2 ^ 63) :
    (s.ea { base := .r8, disp := (c : Int) } - s.gpr .r8).toNat = c := by
  simp only [State.ea]
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofInt]
  omega_using [hc]

/-- Where round `j` of the body finds its round constant `rcw`, and seven
zeros: at word `o` of the table, `8 rcx + 2688 + 64 j` bytes into it. -/
def IotaAt (s : State) (j : Nat) (rcw : Lane) : Prop :=
  ∃ o, (s.gpr .rcx * BitVec.ofNat 64 8 + BitVec.ofInt 64 ((2688 + 64 * j : Nat) : Int)).toNat = 8 * o ∧
    o + 8 ≤ tbl.length ∧ tbl.getD o 0 = rcw ∧ ∀ q, 0 < q → q < 8 → tbl.getD (o + q) 0 = 0

theorem off_iota (s : State) (j : Nat) :
    s.ea { base := .r8, index := some .rcx, scale := 8, disp := ((2688 + 64 * j : Nat) : Int) } - s.gpr .r8 =
      s.gpr .rcx * BitVec.ofNat 64 8 + BitVec.ofInt 64 ((2688 + 64 * j : Nat) : Int) := by
  simp only [State.ea]
  rw [BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel]

theorem IotaAt.keep {s s' : State} (hk : Keep s s') {j : Nat} {rcw : Lane} (h : IotaAt s j rcw) : IotaAt s' j rcw := by
  unfold IotaAt; rw [hk.gpr]; exact h

theorem MasksIn.keep {s s' : State} (hk : Keep s s') (h : MasksIn s) : MasksIn s' := by
  intro k h1 h2; rw [hk.kreg]; exact h k h1 h2

section
variable {St : Nat → KState} {rc : Nat → Lane}

theorem GL.den_idx {c : GL} {f : Nat → GL} {g : Nat → BitVec 64} {y : BitVec 64}
    (hc : c.Den St rc y) (hf : ∀ i < 8, (f i).Den St rc (g i)) : (c.idx f).Den St rc (g (y.toNat % 8)) := by
  cases c <;> simp only [GL.idx] <;> try trivial
  rename_i c
  rw [ofNat_toNat_mod y c 8 (by decide) hc]
  exact hf _ (Nat.mod_lt _ (by decide))

theorem GL.den_idx2 {c : GL} {f h : Nat → GL} {g k : Nat → BitVec 64} {y : BitVec 64}
    (hc : c.Den St rc y) (hf : ∀ i < 8, (f i).Den St rc (g i)) (hh : ∀ i < 8, (h i).Den St rc (k i)) :
    (c.idx2 f h).Den St rc (if y.toNat % 16 < 8 then g (y.toNat % 16) else k (y.toNat % 16 - 8)) := by
  cases c <;> simp only [GL.idx2] <;> try trivial
  rename_i c
  rw [ofNat_toNat_mod y c 16 (by decide) hc]
  have := Nat.mod_lt c (show 16 > 0 by decide)
  split
  · exact hf _ ‹_›
  · exact hh _ (by omega_using [this])

theorem GL.den_rotBy {c : Nat} {x : GL} {z : BitVec 64} (hx : x.Den St rc z) :
    ((GL.cst c).rotBy x).Den St rc (z.rotateLeft (c % 64)) := GL.den_rot _ hx

/-- Registers beyond the thirty-two hold nothing known. -/
theorem Models.get' {a : AS} {s : State} (hm : Models St rc a s) (r : Nat) {j : Nat} (hj : j < 8) :
    (a.get r j).Den St rc (s.vzqword (vr r) j) := by
  by_cases hr : r < 32
  · exact hm.get hr hj
  · have : a.get r j = .junk := by
      simp only [AS.get, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (show a.length ≤ r by omega_using [hr, hm.1])]
      rfl
    rw [this]; trivial

theorem exec_perm (s : State) (d i x : Nat) :
    exec (Op.perm d i x).instr s = some (s.setVz (vr d)
      (qwordLane (fun j => s.vzqword (vr x) ((s.vzqword (vr i) j).toNat % 8)) 0)
      (qwordLane (fun j => s.vzqword (vr x) ((s.vzqword (vr i) j).toNat % 8)) 1)
      (qwordLane (fun j => s.vzqword (vr x) ((s.vzqword (vr i) j).toNat % 8)) 2)
      (qwordLane (fun j => s.vzqword (vr x) ((s.vzqword (vr i) j).toNat % 8)) 3)) := rfl

theorem exec_perm2 (s : State) (d x y : Nat) :
    exec (Op.perm2 d x y).instr s = some (s.setVz (vr d)
      (qwordLane (s.vperm2Qword (vr d) (vr x) (vr y)) 0) (qwordLane (s.vperm2Qword (vr d) (vr x) (vr y)) 1)
      (qwordLane (s.vperm2Qword (vr d) (vr x) (vr y)) 2) (qwordLane (s.vperm2Qword (vr d) (vr x) (vr y)) 3)) := rfl

theorem exec_rol1 (s : State) (d x : Nat) :
    exec (Op.rol1 d x).instr s = some (s.setVz (vr d) (rorQwords (s.vz (vr x) 0) 63) (rorQwords (s.vz (vr x) 1) 63)
      (rorQwords (s.vz (vr x) 2) 63) (rorQwords (s.vz (vr x) 3) 63)) := rfl

theorem exec_tern (s : State) (d x y : Nat) (imm : BitVec 8) :
    exec (Op.tern d x y imm).instr s = some (s.setVz (vr d)
      (ternlog (s.vz (vr d) 0) (s.vz (vr x) 0) (s.vz (vr y) 0) imm)
      (ternlog (s.vz (vr d) 1) (s.vz (vr x) 1) (s.vz (vr y) 1) imm)
      (ternlog (s.vz (vr d) 2) (s.vz (vr x) 2) (s.vz (vr y) 2) imm)
      (ternlog (s.vz (vr d) 3) (s.vz (vr x) 3) (s.vz (vr y) 3) imm)) := rfl

theorem exec_xor (s : State) (d x y : Nat) :
    exec (Op.xor d x y).instr s = some (s.setVz (vr d) (s.vz (vr x) 0 ^^^ s.vz (vr y) 0)
      (s.vz (vr x) 1 ^^^ s.vz (vr y) 1) (s.vz (vr x) 2 ^^^ s.vz (vr y) 2) (s.vz (vr x) 3 ^^^ s.vz (vr y) 3)) := rfl

theorem exec_mov (s : State) (d x : Nat) :
    exec (Op.mov d x).instr s = some (s.setVz (vr d) (s.vz (vr x) 0) (s.vz (vr x) 1) (s.vz (vr x) 2)
      (s.vz (vr x) 3)) := rfl

variable {a : AS} {s : State} (hm : Models St rc a s)
include hm

theorem step_perm {d i x : Nat} (hd : d < 32) :
    ∃ s', exec (Op.perm d i x).instr s = some s' ∧
      Models St rc (a.set d (lanes fun j => (a.get i j).idx (a.get x))) s' ∧ Step d s s' :=
  ⟨_, exec_perm s d i x, hm.setVz hd _ _ fun j hj => by
    rw [qword_qwordLane]; exact GL.den_idx (hm.get' i hj) fun l hl => hm.get' x hl, Step.setVz _ _ _⟩

theorem step_perm2 {d x y : Nat} (hd : d < 32) :
    ∃ s', exec (Op.perm2 d x y).instr s = some s' ∧
      Models St rc (a.set d (lanes fun j => (a.get d j).idx2 (a.get x) (a.get y))) s' ∧ Step d s s' :=
  ⟨_, exec_perm2 s d x y, hm.setVz hd _ _ fun j hj => by
    rw [qword_qwordLane]
    exact GL.den_idx2 (hm.get' d hj) (fun l hl => hm.get' x hl) (fun l hl => hm.get' y hl),
    Step.setVz _ _ _⟩

theorem step_rol1 {d x : Nat} (hd : d < 32) :
    ∃ s', exec (Op.rol1 d x).instr s = some s' ∧
      Models St rc (a.set d (lanes fun j => (a.get x j).rot 1)) s' ∧ Step d s s' :=
  ⟨_, exec_rol1 s d x, hm.setVz hd (fun i => rorQwords (s.vz (vr x) i) 63) _ fun j hj => by
    rw [qword_ror' _ _ mod2_lt, show (63 : BitVec 8).toNat % 64 = 63 from rfl, rotateRight_63']
    exact GL.den_rot 1 (hm.get' x hj), Step.setVz s d (fun i => rorQwords (s.vz (vr x) i) 63)⟩

theorem step_tern (hG : Gens St rc) {d x y : Nat} (imm : BitVec 8) (hd : d < 32) :
    ∃ s', exec (Op.tern d x y imm).instr s = some s' ∧
      Models St rc (a.set d (lanes fun j => GL.tern imm (a.get d j) (a.get x j) (a.get y j))) s' ∧ Step d s s' :=
  ⟨_, exec_tern s d x y imm, hm.setVz hd (fun i => ternlog (s.vz (vr d) i) (s.vz (vr x) i) (s.vz (vr y) i) imm) _
    fun _ hj => GL.den_tern hG mod2_lt imm (hm.get' d hj) (hm.get' x hj) (hm.get' y hj),
    Step.setVz s d (fun i => ternlog (s.vz (vr d) i) (s.vz (vr x) i) (s.vz (vr y) i) imm)⟩

theorem step_xor {d x y : Nat} (hd : d < 32) :
    ∃ s', exec (Op.xor d x y).instr s = some s' ∧
      Models St rc (a.set d (lanes fun j => (a.get x j).xor (a.get y j))) s' ∧ Step d s s' :=
  ⟨_, exec_xor s d x y, hm.setVz hd (fun i => s.vz (vr x) i ^^^ s.vz (vr y) i) _ fun _ hj => by
    rw [qword_xor']; exact GL.den_xor (hm.get' x hj) (hm.get' y hj),
    Step.setVz s d (fun i => s.vz (vr x) i ^^^ s.vz (vr y) i)⟩

theorem step_mov {d x : Nat} (hd : d < 32) :
    ∃ s', exec (Op.mov d x).instr s = some s' ∧
      Models St rc (a.set d (lanes fun j => a.get x j)) s' ∧ Step d s s' :=
  ⟨_, exec_mov s d x, hm.setVz hd (s.vz (vr x)) _ fun _ hj => hm.get' x hj, Step.setVz s d (s.vz (vr x))⟩

theorem step_blend {d k x y : Nat} (hd : d < 32) (hk1 : 2 ≤ k) (hk2 : k < 6) (hM : MasksIn s) :
    ∃ s', exec (Op.blend d k x y).instr s = some s' ∧
      Models St rc (a.set d (lanes fun j => if (maskOf k).testBit j then a.get y j else a.get x j)) s' ∧
        Step d s s' := by
  have hmk := hM k hk1 hk2
  have hex : exec (Op.blend d k x y).instr s = some (s.setVz (vr d)
      (maskLane 8 (s.kreg (kr k)) (s.vz (vr y) 0) (s.vz (vr x) 0) 0)
      (maskLane 8 (s.kreg (kr k)) (s.vz (vr y) 1) (s.vz (vr x) 1) 1)
      (maskLane 8 (s.kreg (kr k)) (s.vz (vr y) 2) (s.vz (vr x) 2) 2)
      (maskLane 8 (s.kreg (kr k)) (s.vz (vr y) 3) (s.vz (vr x) 3) 3)) := by
    rcases (by omega_using [hk1, hk2] : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl <;> rfl
  refine ⟨_, hex, hm.setVz hd (fun i => maskLane 8 (s.kreg (kr k)) (s.vz (vr y) i) (s.vz (vr x) i) i) _
    fun j hj => ?_, Step.setVz s d (fun i => maskLane 8 (s.kreg (kr k)) (s.vz (vr y) i) (s.vz (vr x) i) i)⟩
  rw [qword_maskLane _ _ _ (div2_lt hj) mod2_lt, show 2 * (j / 2) + j % 2 = j by omega_using [], hmk,
    BitVec.getLsbD_ofNat, decide_eq_true (show j < 64 by omega_using [hj]), Bool.true_and]
  split
  · exact hm.get' y hj
  · exact hm.get' x hj

theorem step_ldc {d k : Nat} (hd : d < 32) (hk' : k < 2 ^ 32) (hk : 5 * k + 8 ≤ tbl.length) (h8 : s.gpr .r8 = s.syms tblName) :
    ∃ s', exec (Op.ldc d k).instr s = some s' ∧ Models St rc (a.set d (cLanes k)) s' ∧ Step d s s' := by
  have hc : 40 * k < 2 ^ 63 := by omega_using [hk']
  refine ⟨_, exec_tbl h8 (by rw [off_disp s _ hc]; omega_using []) hk rfl rfl, ?_, Step.setVz _ _ _⟩
  exact hm.setVz hd _ _ fun j hj => by
    simp only [EMemOp.lane, GL.Den]
    rw [tblZ_qword _ _ hj, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem step_rolv {d x k : Nat} (hd : d < 32) (hk' : k < 2 ^ 32) (hk : 5 * k + 8 ≤ tbl.length) (h8 : s.gpr .r8 = s.syms tblName) :
    ∃ s', exec (Op.rolv d x k).instr s = some s' ∧
      Models St rc (a.set d (lanes fun j => (GL.cst (tbl.getD (5 * k + j) 0).toNat).rotBy (a.get x j))) s' ∧
        Step d s s' := by
  have hc : 40 * k < 2 ^ 63 := by omega_using [hk']
  refine ⟨_, exec_tbl h8 (by rw [off_disp s _ hc]; omega_using []) hk rfl rfl, ?_, Step.setVz _ _ _⟩
  exact hm.setVz hd _ _ fun j hj => by
    simp only [EMemOp.lane]
    rw [qword_rolv _ _ mod2_lt, tblZ_qword _ _ hj]
    exact GL.den_rotBy (hm.get' x hj)

theorem step_iota (hG : Gens St rc) {d j : Nat} (hd : d < 32) (h8 : s.gpr .r8 = s.syms tblName)
    (hi : IotaAt s j (rc j)) :
    ∃ s', exec (Op.iota d j).instr s = some s' ∧
      Models St rc (a.set d (lanes fun q => ((a.get d q).xor ((rcLanes j).getD q .junk)).norm)) s' ∧ Step d s s' := by
  obtain ⟨o, ho, hl, h0, hz⟩ := hi
  refine ⟨_, exec_tbl h8 (by rw [off_iota, ho]) hl rfl rfl, ?_, Step.setVz _ _ _⟩
  refine hm.setVz hd _ _ fun q hq => GL.den_norm hG ?_
  simp only [EMemOp.lane]
  show GL.Den St rc _ (qword (_ ^^^ _) _)
  rw [qword_xor', tblZ_qword _ _ hq]
  refine GL.den_xor (hm.get' d hq) ?_
  rw [rcLanes, lanes_get _ hq]
  split
  · subst_vars; simp only [GL.Den, Val.den, Proof.Sha3.Zmm.linD_zero, Proof.Sha3.Zmm.andsD, Bool.cond_true, zx,
      Nat.add_zero, h0]
  · simp only [GL.Den, hz q (by omega_using [‹¬q = 0›]) hq]; rfl

/-- Whether an instruction is a `ι`. -/
def opIsIota : Op → Bool
  | .iota .. => true
  | _ => false

omit hm in
/-- `absStep` is sound. -/
theorem absStep_ok (hG : Gens St rc) {op : Op} {a' : AS} (h : absStep op a = some a') (hm : Models St rc a s)
    (h8 : s.gpr .r8 = s.syms tblName) (hM : MasksIn s) (hi : opIsIota op = true → ∀ j < 3, IotaAt s j (rc j)) :
    ∃ s', exec op.instr s = some s' ∧ Models St rc a' s' ∧ Step (opDst op) s s' := by
  cases op with
  | perm d i x => simp only [absStep] at h; split at h <;> cases h; exact step_perm hm ‹_›
  | perm2 d x y => simp only [absStep] at h; split at h <;> cases h; exact step_perm2 hm ‹_›
  | rolv d x k =>
    simp only [absStep] at h; split at h <;> cases h
    obtain ⟨hd, hk', hk⟩ := ‹_ ∧ _›
    exact step_rolv hm hd hk' hk h8
  | rol1 d x => simp only [absStep] at h; split at h <;> cases h; exact step_rol1 hm ‹_›
  | tern d x y imm => simp only [absStep] at h; split at h <;> cases h; exact step_tern hm hG imm ‹_›
  | xor d x y => simp only [absStep] at h; split at h <;> cases h; exact step_xor hm ‹_›
  | mov d x => simp only [absStep] at h; split at h <;> cases h; exact step_mov hm ‹_›
  | blend d k x y =>
    simp only [absStep] at h; split at h <;> cases h
    obtain ⟨hd, hk1, hk2⟩ := ‹_ ∧ _›
    exact step_blend hm hd hk1 hk2 hM
  | ldc d k =>
    simp only [absStep] at h; split at h <;> cases h
    obtain ⟨hd, hk', hk⟩ := ‹_ ∧ _›
    exact step_ldc hm hd hk' hk h8
  | iota d j =>
    simp only [absStep] at h; split at h <;> cases h
    obtain ⟨hd, hj⟩ := ‹_ ∧ _›
    exact step_iota hm hG hd h8 (hi rfl j hj)

omit hm in
/-- `absRun` is sound. -/
theorem absRun_ok (hG : Gens St rc) : ∀ {ops : List Op} {a a' : AS} {s : State}, absRun ops a = some a' →
    Models St rc a s → s.gpr .r8 = s.syms tblName → MasksIn s →
    (ops.any opIsIota = true → ∀ j < 3, IotaAt s j (rc j)) →
    WP isa (.block (ops.map Op.instr)) s fun s' => Models St rc a' s' ∧ Keep s s' ∧
      ∀ v, (∀ op ∈ ops, vr (opDst op) ≠ v) → ∀ i < 4, s'.vz v i = s.vz v i
  | [], _, _, s, h, hm, _, _, _ => by cases h; exact WP.block_nil ⟨hm, Keep.refl s, fun _ _ _ _ => rfl⟩
  | op :: ops, a, a', s, h, hm, h8, hM, hi => by
    simp only [absRun, Option.bind_eq_some_iff] at h
    obtain ⟨a₁, h₁, h₂⟩ := h
    obtain ⟨s₁, he, hm₁, hk₁⟩ := absStep_ok hG h₁ hm h8 hM fun hh => hi (by rw [List.any_cons, hh]; rfl)
    rw [List.map_cons, WP.block_cons_iff]
    have hk₁' := hk₁.toKeep
    exact ⟨s₁, he, WP.mono (absRun_ok hG h₂ hm₁ (by rw [hk₁'.gpr, hk₁'.syms]; exact h8) (hM.keep hk₁')
      (fun hh j hj => (hi (by rw [List.any_cons, hh, Bool.or_true]) j hj).keep hk₁')) fun s' ⟨m, k', v'⟩ => ⟨m, hk₁'.trans k', fun v hv i hi => by
        rw [v' v (fun o ho => hv o (List.mem_cons_of_mem _ ho)) i hi,
          hk₁.vz v (Ne.symm (hv op List.mem_cons_self)) i hi]⟩⟩

end

/-! ## Lines -/

/-- The constant vectors kept in registers: `zmm r` holds constant vector `k`. -/
def pinned : List (Nat × Nat) := [(8, 0), (6, 1), (5, 2), (7, 3)]

/-- Lane `i` of generation `g`. -/
def atom (g i : Nat) : GL := .val g ⟨Forms.atom i, [], false⟩

/-- Quadword `j` of line `r` of generation `g`: lane `(j, Y r j)`. -/
def lineAt (g r j : Nat) : GL := atom g (j + 5 * Y r j)

/-- Line `r` of generation `g`, and nothing known of quadwords 5–7. -/
def lineReg (g r : Nat) : List GL := lanes fun j => if j < 5 then lineAt g r j else .junk

/-- The constant vector kept in `zmm r`, if any. -/
def pinOf (r : Nat) : Option Nat := (pinned.find? (·.1 = r)).map (·.2)

/-- The lines of generation `g` in `zmm0`–`zmm4`, and the constant vectors kept in registers. -/
def initAS (g : Nat) : AS :=
  (List.range 32).map fun r =>
    if r < 5 then lineReg g r else match pinOf r with | some k => cLanes k | none => lanes fun _ => GL.junk

/-- The lines of generation `g` are in `zmm0`–`zmm4`, and the constant vectors where they are kept. -/
def outOk (g : Nat) (a : AS) : Bool :=
  (List.range 5).all (fun r => (List.range 5).all fun j => a.get r j == lineAt g r j) &&
    pinned.all fun (r, k) => decide (r < 32) && (List.range 8).all fun j => a.get r j == (cLanes k).getD j .junk

/-- The body's three rounds take the lines of generation 0 to those of generation 3. -/
def bodyOk : Bool :=
  match absRun rounds (initAS 0) with
  | some a => outOk 3 a
  | none => false

theorem bodyOk_eq : bodyOk = true := by lit_decide

/-- The lanes `A` are in the lines, and the constant vectors where they are kept. -/
structure Holds (A : KState) (s : State) : Prop where
  lanes : ∀ r < 5, ∀ x < 5, s.vzqword (vr r) x = A[x + 5 * Y r x]!
  pins : ∀ p ∈ pinned, ∀ j < 8, s.vzqword (vr p.1) j = tbl.getD (5 * p.2 + j) 0

theorem Y_lt : ∀ r < 5, ∀ x < 5, x + 5 * Y r x < 25 := by decide

section
variable {St : Nat → KState} {rc : Nat → Lane}

theorem atom_den {g i : Nat} {x : BitVec 64} : (atom g i).Den St rc x ↔ x = (St g)[i]! := by
  simp only [atom, GL.Den, Val.den, Proof.Sha3.Zmm.linD_atom, Proof.Sha3.Zmm.andsD,
    Bool.cond_false, Proof.Sha3.Zmm.xz]

theorem lineAt_den {g r j : Nat} {x : BitVec 64} :
    (lineAt g r j).Den St rc x ↔ x = (St g)[j + 5 * Y r j]! := by
  simp only [lineAt, atom, GL.Den, Val.den, Proof.Sha3.Zmm.linD_atom, Proof.Sha3.Zmm.andsD,
    Bool.cond_false, Proof.Sha3.Zmm.xz]

theorem cLanes_den {k j : Nat} (hj : j < 8) {x : BitVec 64} :
    ((cLanes k).getD j .junk).Den St rc x ↔ x = tbl.getD (5 * k + j) 0 := by
  rw [cLanes, lanes_get _ hj]
  simp only [GL.Den, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem pinOf_some {r k : Nat} (h : pinOf r = some k) : (r, k) ∈ pinned := by
  simp only [pinOf, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  have := List.find?_some hp
  simp only [decide_eq_true_eq] at this
  rw [← this]
  exact List.mem_of_find?_eq_some hp

theorem initAS_get (g : Nat) {r : Nat} (j : Nat) (hr : r < 32) :
    (initAS g).get r j = (if r < 5 then lineReg g r else match pinOf r with
      | some k => cLanes k | none => lanes fun _ => GL.junk).getD j GL.junk := by
  show (((List.range 32).map _).getD r []).getD j GL.junk = _
  rw [List.getD_eq_getElem?_getD (l := (List.range 32).map _), List.getElem?_map, List.getElem?_range hr,
    Option.map_some, Option.getD_some]

theorem models_init {g : Nat} {s : State} (hH : Holds (St g) s) : Models St rc (initAS g) s := by
  refine ⟨by simp [initAS], fun r hr j hj => ?_⟩
  rw [initAS_get g j hr]
  split
  · rename_i h5
    rw [lineReg, lanes_get _ hj]
    split
    · rename_i h
      exact (lineAt_den).2 (hH.lanes r h5 j h)
    · trivial
  · split
    · rename_i k hk
      exact (cLanes_den hj).2 (hH.pins _ (pinOf_some hk) j hj)
    · rw [lanes_get _ hj]; trivial

theorem holds_out {g : Nat} {a : AS} {s : State} (h : outOk g a = true) (hm : Models St rc a s) :
    Holds (St g) s := by
  simp only [outOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨hl, hp⟩ := h
  refine ⟨fun r hr x hx => ?_, fun p hp' j hj => ?_⟩
  · have := hm.get (show r < 32 by omega_using [hr]) (show x < 8 by omega_using [hx])
    rw [hl r hr x hx] at this
    exact (lineAt_den).1 this
  · obtain ⟨h1, h2⟩ := hp p hp'
    have := hm.get h1 hj
    rw [h2 j hj] at this
    exact (cLanes_den hj).1 this

end

/-- The generations of the body's rounds, from `A`, with the round constants `rc`. -/
def gen (A : KState) (rc : Nat → Lane) : Nat → KState
  | 0 => A
  | g + 1 => Proof.Sha3.outState (gen A rc g) (rc g)

theorem gens (A : KState) (rc : Nat → Lane) : Gens (gen A rc) rc := fun _ => rfl

/-- The body's three rounds, with round constants `rc 0`, `rc 1` and `rc 2`. -/
theorem rounds_ok {A : KState} {rc : Nat → Lane} {s : State} (hH : Holds A s) (h8 : s.gpr .r8 = s.syms tblName)
    (hM : MasksIn s) (hi : ∀ j < 3, IotaAt s j (rc j)) :
    WP isa (.block (rounds.map Op.instr)) s fun s' => Holds (gen A rc 3) s' ∧ Keep s s' := by
  have hok := bodyOk_eq
  unfold bodyOk at hok
  split at hok
  · rename_i a ha
    exact WP.mono (absRun_ok (gens A rc) ha (models_init (g := 0) hH) h8 hM fun _ => hi)
      fun s' ⟨m, kp, _⟩ => ⟨holds_out hok m, kp⟩
  · cases hok

/-! ## Rows -/

theorem AS.get_range (f : Nat → List GL) {r : Nat} (j : Nat) (hr : r < 32) :
    AS.get ((List.range 32).map f) r j = (f r).getD j GL.junk := by
  show (((List.range 32).map f).getD r []).getD j GL.junk = _
  rw [List.getD_eq_getElem?_getD (l := (List.range 32).map f), List.getElem?_map, List.getElem?_range hr,
    Option.map_some, Option.getD_some]

/-- Nothing known of a register. -/
def junkL : List GL := lanes fun _ => GL.junk

/-- Row `y` of generation `g` in `zmm (9 + y)`, nothing known of the other registers. -/
def rowsAS (g : Nat) : AS :=
  (List.range 32).map fun r => if 9 ≤ r ∧ r < 14 then lanes (fun x => if x < 5 then atom g (x + 5 * (r - 9)) else
    GL.junk) else junkL

/-- The lines of generation `g`, nothing known of the other registers. -/
def linesAS (g : Nat) : AS := (List.range 32).map fun r => if r < 5 then lineReg g r else junkL

/-- The constant vectors the prologue loads. -/
def pinOps : List Op := [.ldc 8 0, .ldc 6 1, .ldc 5 2, .ldc 7 3]

/-- The prologue takes the rows to the lines, and loads the constant vectors. -/
def protoOk : Bool :=
  match absRun (toLines ++ pinOps) (rowsAS 0) with
  | some a => outOk 0 a
  | none => false

theorem protoOk_eq : protoOk = true := by lit_decide

/-- The rows of generation `g` are in `zmm9`–`zmm13`. -/
def rowsOk (g : Nat) (a : AS) : Bool :=
  (List.range 5).all fun y => (List.range 5).all fun x => a.get (9 + y) x == atom g (x + 5 * y)

/-- The epilogue takes the lines to the rows. -/
def epiOk : Bool :=
  match absRun toRows (linesAS 0) with
  | some a => rowsOk 0 a
  | none => false

theorem epiOk_eq : epiOk = true := by lit_decide

/-- Each line's quadwords of the rows, gathered to `zmm14`. -/
def gatherOk : Bool :=
  (List.range 5).all fun r => match absRun (gather 14 fun x => 9 + Y r x) (rowsAS 0) with
    | some a => (List.range 5).all fun x => a.get 14 x == atom 0 (x + 5 * Y r x)
    | none => false

theorem gatherOk_eq : gatherOk = true := by lit_decide

theorem noIota_toLines : (toLines ++ pinOps).any opIsIota = false := by decide
theorem noIota_toRows : toRows.any opIsIota = false := by decide
theorem noIota_gather : ∀ r < 5, (gather 14 fun x => 9 + Y r x).any opIsIota = false := by decide

section
variable {St : Nat → KState} {rc : Nat → Lane}

theorem junkL_den {j : Nat} (hj : j < 8) (x : BitVec 64) : (junkL.getD j GL.junk).Den St rc x := by
  rw [junkL, lanes_get _ hj]; trivial

/-- The rows of `St g` are in `zmm9`–`zmm13`. -/
def RowsIn (St : Nat → KState) (g : Nat) (s : State) : Prop :=
  ∀ y < 5, ∀ x < 5, s.vzqword (vr (9 + y)) x = (St g)[x + 5 * y]!

theorem models_rows {g : Nat} {s : State} (h : RowsIn St g s) : Models St rc (rowsAS g) s := by
  refine ⟨by simp [rowsAS], fun r hr j hj => ?_⟩
  rw [rowsAS, AS.get_range _ j hr]
  split
  · rename_i h9
    rw [lanes_get _ hj]
    split
    · rename_i h5
      refine atom_den.2 ?_
      have := h (r - 9) (by omega_using [h9]) j h5
      rw [show 9 + (r - 9) = r by omega_using [h9]] at this
      exact this
    · trivial
  · exact junkL_den hj _

theorem models_lines {g : Nat} {s : State} (hH : Holds (St g) s) : Models St rc (linesAS g) s := by
  refine ⟨by simp [linesAS], fun r hr j hj => ?_⟩
  rw [linesAS, AS.get_range _ j hr]
  split
  · rename_i h5
    rw [lineReg, lanes_get _ hj]
    split
    · rename_i h
      exact (lineAt_den).2 (hH.lanes r h5 j h)
    · trivial
  · exact junkL_den hj _

theorem rows_out {g : Nat} {a : AS} {s : State} (h : rowsOk g a = true) (hm : Models St rc a s) : RowsIn St g s := by
  simp only [rowsOk, List.all_eq_true, beq_iff_eq, List.mem_range] at h
  intro y hy x hx
  have := hm.get (show 9 + y < 32 by omega_using [hy]) (show x < 8 by omega_using [hx])
  rw [h y hy x hx] at this
  exact atom_den.1 this

end

end VG.Proof.Sha3.X86_64.Lines
