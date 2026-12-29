module

public import VerifiedGarbage.Impl.MlKem.AArch64.VecCodec
public import VerifiedGarbage.Proof.MlKem.AArch64.Vec
public import VerifiedGarbage.Proof.MlKem.AArch64.Wp
import VerifiedGarbage.Proof.Blowfish.AArch64.Lanes
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.AArch64.Common
import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Halves
import VerifiedGarbage.Proof.MlKem.AArch64.NttVec
import VerifiedGarbage.Proof.MlKem.Mem

-- separate module: the loops' symbolic execution is one stage of the codecs' proof, so that a change to the codecs' arithmetic does not rebuild it

/-! # AArch64 ML-KEM codecs: running a loop of vector code -/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.VecCodec

/-!
# Where the bits of AArch64 vectors come from

Permutations of lanes, shifts, SLI, SRI, TBL, AND and BIT with constants, and products by constant
powers of two only move bits: each bit of the result is a bit of an operand, or zero.
`trace` follows a bit back through a block of them, and `trace_ok` says that it is that bit.
So what a block that packs or unpacks fields computes is checked bit by bit, by evaluation.
-/

section

open VG VG.AArch64 VG.Proof.MlKem.AArch64

/-- Where a bit comes from: bit `i` of `r`, or zero. -/
inductive Src
  | bit (r : VReg) (i : Nat)
  | zero
  deriving DecidableEq

def Src.val (v : VReg → BitVec 128) : Src → Bool
  | .bit r i => (v r).getLsbD i
  | .zero => false

/-- The constants in registers. -/
abbrev Consts := List (VReg × Nat)

def Consts.get (C : Consts) (r : VReg) : Option Nat := List.lookup r C

/-- The registers hold their constants. -/
def Consts.Ok (C : Consts) (s : State) : Prop := ∀ p ∈ C, s.v p.1 = BitVec.ofNat 128 p.2

/-- The operand (the second if `true`) and its lane that lane `e` of a permutation of `n` lanes is. -/
def permLane (op : VPermOp) (n e : Nat) : Bool × Nat :=
  match op with
  | .zip1 => (e % 2 == 1, e / 2)
  | .zip2 => (e % 2 == 1, n / 2 + e / 2)
  | .trn1 => (e % 2 == 1, 2 * (e / 2))
  | .trn2 => (e % 2 == 1, 2 * (e / 2) + 1)
  | .uzp1 => (Nat.ble n (2 * e), if n ≤ 2 * e then 2 * e - n else 2 * e)
  | .uzp2 => (Nat.ble n (2 * e + 1), if n ≤ 2 * e + 1 then 2 * e + 1 - n else 2 * e + 1)

/-- Bit `i` of a shift by `sh` of lanes of `w` bits of `n`, into `d`. -/
def shiftSrc (op : VShiftOp) (w sh : Nat) (d n : VReg) (i : Nat) : Option Src :=
  let j := i % w
  match op with
  | .shl => some (if j < sh then .zero else .bit n (i - sh))
  | .ushr => some (if j + sh < w then .bit n (i + sh) else .zero)
  | .sli => some (if j < sh then .bit d i else .bit n (i - sh))
  | .sri => some (if j + sh < w then .bit n (i + sh) else .bit d i)
  | _ => none

/-- Bit `i` of the product of lanes of `w` bits of `n` by the constant `c`, if the lane's constant is
a power of two. -/
def mulSrc (w c : Nat) (n : VReg) (i : Nat) : Option Src :=
  let x := c / 2 ^ (w * (i / w)) % 2 ^ w
  let k := x.log2
  if x = 2 ^ k then some (if i % w < k then .zero else .bit n (i - k)) else none

/-- Bit `i` of what `op` writes. -/
def opSrc (C : Consts) (op : VOp) (i : Nat) : Option Src :=
  match op with
  | .perm p a _ n m =>
    let w := a.esize
    let q := permLane p (128 / w) (i / w)
    some (.bit (if q.1 then m else n) (w * q.2 + i % w))
  | .shift o a d n sh => shiftSrc o a.esize sh d n i
  | .logic .and _ n m => (C.get m).map fun c => if c.testBit i then .bit n i else .zero
  | .bsel .bit d n m => (C.get m).map fun c => if c.testBit i then .bit n i else .bit d i
  | .tbl _ n m => (C.get m).map fun c =>
    let x := c / 2 ^ (8 * (i / 8)) % 256
    if x < 16 then .bit n (8 * x + i % 8) else .zero
  | .tblN false len _ n m => (C.get m).map fun c =>
    let x := c / 2 ^ (8 * (i / 8)) % 256
    if x < 16 * len then .bit (Nat.repeat VReg.succ (x / 16) n) (8 * (x % 16) + i % 8) else .zero
  | .mulH .mul _ n m => (C.get m).bind fun c => mulSrc 16 c n i
  | .mul _ n m => (C.get m).bind fun c => mulSrc 32 c n i
  | _ => none

/-- The register `op` writes, for the operations of `opSrc` that never fault. -/
def dest : VOp → Option VReg
  | .perm _ _ d _ _ => some d
  | .shift o a d _ sh => if o.ok a.esize sh then some d else none
  | .logic _ d _ _ => some d
  | .bsel _ d _ _ => some d
  | .tbl d _ _ => some d
  | .tblN _ len d _ _ => if 1 ≤ len ∧ len ≤ 4 then some d else none
  | .mulH .mul d _ _ => some d
  | .mul d _ _ => some d
  | _ => none

/-- Where bit `i` of `r` after `ops` comes from. -/
def trace (C : Consts) : List VOp → VReg → Nat → Option Src
  | [], r, i => some (.bit r i)
  | op :: ops, r, i =>
    match trace C ops r i with
    | some (.bit r' i') =>
      if dest op = some r' then (if i' < 128 then opSrc C op i' else none) else some (.bit r' i')
    | x => x

/-- The operations write registers of `ds`, none of them a constant. -/
def Writes (C : Consts) (ds : List VReg) (ops : List VOp) : Bool :=
  ops.all fun op => match dest op with
    | some d => ds.contains d && (C.get d).isNone
    | none => false

/-! ## The bits of one operation -/

theorem getLsbD_ofVHalves (f : Nat → BitVec 16) {k r : Nat} (hk : k < 8) (hr : r < 16) :
    (ofVHalves f).getLsbD (16 * k + r) = (f k).getLsbD r := by
  rw [← Ntt16.getLsbD_vhalf _ _ hr, Ntt16.vhalf_ofVHalves _ hk]

theorem getLsbD_ofVWords (f : Nat → BitVec 32) {k r : Nat} (hk : k < 4) (hr : r < 32) :
    (ofVWords (f 0) (f 1) (f 2) (f 3)).getLsbD (32 * k + r) = (f k).getLsbD r := by
  simp only [ofVWords, getLsbD_append_block _ _ _ hr]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    simp only [↓reduceIte, Nat.reduceSub, Nat.reduceEqDiff, Nat.mul_zero, Nat.zero_add]
  | _ + 4, h => exact absurd h (by omega_using [])

theorem getLsbD_ofVDwords (f : Nat → BitVec 64) {k r : Nat} (hk : k < 2) (hr : r < 64) :
    (ofVDwords (f 0) (f 1)).getLsbD (64 * k + r) = (f k).getLsbD r := by
  simp only [ofVDwords, getLsbD_append_block _ _ _ hr]
  match k, hk with
  | 0, _ | 1, _ =>
    simp only [↓reduceIte, Nat.reduceSub, Nat.reduceEqDiff, Nat.mul_zero, Nat.zero_add]
  | _ + 2, h => exact absurd h (by omega_using [])

/-- The lanes of `a`. -/
def nl (a : VArr) : Nat := 128 / a.esize

theorem getLsbD_ofLanes (a : VArr) (ls : List (BitVec 128)) {k r : Nat} (hk : k < nl a) (hr : r < a.esize) :
    (a.ofLanes ls).getLsbD (a.esize * k + r) = (ls.getD k 0).getLsbD r := by
  have h {w : Nat} (x : BitVec 128) (h : r < w) : (x.setWidth w).getLsbD r = x.getLsbD r := by
    simp only [BitVec.getLsbD_setWidth, h, decide_true, Bool.true_and]
  cases a
  · exact (getLsbD_ofVWords (fun e => (ls.getD e 0).setWidth 32) hk hr).trans (h _ hr)
  · exact (getLsbD_ofVDwords (fun e => (ls.getD e 0).setWidth 64) hk hr).trans (h _ hr)
  · exact (getLsbD_ofVBytes (fun e => (ls.getD e 0).setWidth 8) hk hr).trans (h _ hr)
  · exact (getLsbD_ofVHalves (fun e => (ls.getD e 0).setWidth 16) hk hr).trans (h _ hr)

theorem lanes_eq (a : VArr) (x : BitVec 128) :
    a.lanes x = (List.range (nl a)).map fun k => (x.extractLsb' (a.esize * k) a.esize).setWidth 128 := by
  cases a <;> rfl

theorem lanes_length (a : VArr) (x : BitVec 128) : (a.lanes x).length = nl a := by
  rw [lanes_eq, List.length_map, List.length_range]

theorem getLsbD_lanes (a : VArr) (x : BitVec 128) {k r : Nat} (hk : k < nl a) (hr : r < a.esize) :
    ((a.lanes x).getD k 0).getLsbD r = x.getLsbD (a.esize * k + r) := by
  have hw : a.esize ≤ 64 := by cases a <;> decide
  rw [lanes_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some,
    Option.getD_some, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  simp only [hr, show r < 128 by omega_using [hr, hw], decide_true, Bool.true_and]

theorem getLsbD_map2 (a : VArr) (f : (w : Nat) → BitVec w → BitVec w → BitVec w) (x y : BitVec 128)
    {k r : Nat} (hk : k < nl a) (hr : r < a.esize) :
    (a.map2 f x y).getLsbD (a.esize * k + r) =
      (f a.esize (x.extractLsb' (a.esize * k) a.esize) (y.extractLsb' (a.esize * k) a.esize)).getLsbD r := by
  cases a
  · exact getLsbD_ofVWords (fun e => f 32 (vword x e) (vword y e)) hk hr
  · exact getLsbD_ofVDwords (fun e => f 64 (vdword x e) (vdword y e)) hk hr
  · exact getLsbD_ofVBytes (fun e => f 8 (vbyte x e) (vbyte y e)) hk hr
  · exact getLsbD_ofVHalves (fun e => f 16 (vhalf x e) (vhalf y e)) hk hr

theorem nl_two (a : VArr) : 2 * (nl a / 2) = nl a := by cases a <;> decide

/-- A bit of a permutation. -/
theorem getLsbD_perm (op : VPermOp) (a : VArr) (x y : BitVec 128) {k r : Nat} (hk : k < nl a)
    (hr : r < a.esize) :
    (op.eval a x y).getLsbD (a.esize * k + r) =
      (if (permLane op (nl a) k).1 then y else x).getLsbD (a.esize * (permLane op (nl a) k).2 + r) := by
  have two := nl_two a
  have hx {i : Nat} (hi : i < nl a) := getLsbD_lanes a x hi hr
  have hy {i : Nat} (hi : i < nl a) := getLsbD_lanes a y hi hr
  have hu {i : Nat} (hi : i < 2 * nl a) : ((a.lanes x ++ a.lanes y).getD i 0).getLsbD r =
      (if nl a ≤ i then y else x).getLsbD (a.esize * (if nl a ≤ i then i - nl a else i) + r) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append, lanes_length]
    by_cases h : i < nl a
    · rw [ite_eq_left h, ← List.getD_eq_getElem?_getD, hx h, ite_eq_right (by omega_using [h]),
        ite_eq_right (by omega_using [h])]
    · rw [ite_eq_right h, ← List.getD_eq_getElem?_getD, hy (by omega_using [hi, h]), ite_eq_left (by omega_using [h]),
        ite_eq_left (by omega_using [h])]
  have hm (f : Nat → BitVec 128) : ((List.range (nl a)).map f).getD k 0 = f k := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; rfl
  unfold VPermOp.eval
  dsimp only
  rw [getLsbD_ofLanes a _ hk hr]
  simp only [lanes_length]
  have odd : (k % 2 == 1) = decide (¬ k % 2 = 0) := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h] <;> rfl
  cases op <;> simp only [permLane, odd, decide_eq_true_eq, ite_not, Nat.ble_eq]
  case uzp1 => rw [hm, hu (by omega_using [hk])]
  case uzp2 => rw [hm, hu (by omega_using [hk])]
  all_goals
    rw [Blowfish.AArch64.getD_pairs _ _ _ _ _ (by omega_using [hk, two])]
    split
    · exact hx (by omega_using [hk, two])
    · exact hy (by omega_using [hk, two])

/-- A bit of a shift. -/
theorem getLsbD_shift {op : VShiftOp} {w sh : Nat} {d n : VReg} (v : VReg → BitVec 128) {k r : Nat} (hr : r < w)
    {src : Src} (h : shiftSrc op w sh d n (w * k + r) = some src) :
    (op.eval sh w ((v d).extractLsb' (w * k) w) ((v n).extractLsb' (w * k) w)).getLsbD r = src.val v := by
  have e : (w * k + r) % w = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  simp only [shiftSrc, e] at h
  cases op <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h
  case shl =>
    by_cases c : r < sh
    · simp [VShiftOp.eval, c, Src.val]
    · simp only [VShiftOp.eval, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', c, ite_false, Src.val, hr,
        decide_true, decide_false, Bool.not_false, Bool.true_and, show r - sh < w by omega_using [hr]]
      exact congrArg _ (by omega_using [c])
  case ushr =>
    by_cases c : r + sh < w
    · simp only [VShiftOp.eval, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', c, ite_true, Src.val,
        show sh + r < w by omega_using [c], decide_true, Bool.true_and]
      exact congrArg _ (by omega_using [])
    · simp only [VShiftOp.eval, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', c, ite_false, Src.val,
        show ¬ sh + r < w by omega_using [c], decide_false, Bool.false_and]
  case sri =>
    by_cases c : r + sh < w
    · simp only [VShiftOp.eval, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_allOnes,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', c, ite_true, Src.val,
        show sh + r < w by omega_using [c], decide_true, Bool.true_and, Bool.not_true, Bool.and_false, Bool.false_or]
      exact congrArg _ (by omega_using [])
    · simp only [VShiftOp.eval, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_allOnes,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', c, ite_false, Src.val, hr,
        show ¬ sh + r < w by omega_using [c], decide_true, decide_false, Bool.true_and, Bool.false_and,
        Bool.not_false, Bool.and_true, Bool.or_false]
  case sli =>
    by_cases c : r < sh
    · simp only [VShiftOp.eval, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_allOnes,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', c, ite_true, Src.val, hr, decide_true,
        Bool.true_and, Bool.not_true, Bool.false_and, Bool.and_false, Bool.not_false, Bool.and_true, Bool.or_false]
    · simp only [VShiftOp.eval, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_allOnes,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', c, ite_false, Src.val, hr, decide_true, decide_false,
        show r - sh < w by omega_using [hr], Bool.true_and, Bool.not_true, Bool.not_false, Bool.and_false, Bool.false_or]
      exact congrArg _ (by omega_using [c])

/-- A bit of a product by a power of two. -/
theorem getLsbD_mul {w c : Nat} {n : VReg} (v : VReg → BitVec 128) {x : BitVec 128} (hx : x = BitVec.ofNat 128 c)
    {k r : Nat} (hr : r < w) (hk : w * k + w ≤ 128) {src : Src} (h : mulSrc w c n (w * k + r) = some src) :
    ((v n).extractLsb' (w * k) w * x.extractLsb' (w * k) w).getLsbD r = src.val v := by
  have hw : 0 < w := by omega_using [hr]
  have e : (w * k + r) % w = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have e' : (w * k + r) / w = k := by rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hr, Nat.add_zero]
  simp only [mulSrc, e, e'] at h
  have hc : (x.extractLsb' (w * k) w).toNat = c / 2 ^ (w * k) % 2 ^ w := by
    rw [hx, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [show 128 = w * k + (128 - w * k) by omega_using [hk], Nat.pow_add, Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega_using [hk]))]
  generalize c / 2 ^ (w * k) % 2 ^ w = y at h hc
  split at h
  · rename_i hy
    generalize y.log2 = j at h hy
    subst hy
    have hs : (v n).extractLsb' (w * k) w * x.extractLsb' (w * k) w = (v n).extractLsb' (w * k) w <<< j := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, hc, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rw [hs, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb']
    cases Option.some.inj h
    by_cases c : r < j
    · simp [c, Src.val]
    · simp only [c, ite_false, Src.val, hr, decide_true, decide_false, Bool.not_false, Bool.true_and,
        show r - j < w by omega_using [hr]]
      exact congrArg _ (by omega_using [c])
  · cases h

theorem Consts.get_ok {C : Consts} {s : State} (h : C.Ok s) {r : VReg} {c : Nat} (hr : C.get r = some c) :
    s.v r = BitVec.ofNat 128 c := by
  unfold Consts.get at hr
  induction C with
  | nil => cases hr
  | cons p C ih =>
    obtain ⟨a, b⟩ := p
    rw [List.lookup_cons] at hr
    split at hr
    · rename_i e
      cases hr
      rw [eq_of_beq e]
      exact h (a, c) (List.mem_cons_self ..)
    · exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) hr

theorem byte_const (c : Nat) {b : Nat} (hb : b < 16) :
    (vbyte (BitVec.ofNat 128 c) b).toNat = c / 2 ^ (8 * b) % 256 := by
  rw [vbyte, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    show 128 = 8 * b + (128 - 8 * b) by omega_using [hb], Nat.pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega_using [hb]))]

theorem split_bit (a : VArr) {i : Nat} (hi : i < 128) :
    i / a.esize < nl a ∧ i % a.esize < a.esize ∧ a.esize * (i / a.esize) + i % a.esize = i := by
  refine ⟨?_, ?_, Nat.div_add_mod _ _⟩
  · cases a
    · exact (by omega_using [hi] : i / 32 < 4)
    · exact (by omega_using [hi] : i / 64 < 2)
    · exact (by omega_using [hi] : i / 8 < 16)
    · exact (by omega_using [hi] : i / 16 < 8)
  · exact Nat.mod_lt _ (by cases a <;> decide)

/-- What `op` writes: bit `i` is the bit that `opSrc` says. -/
theorem op_ok {C : Consts} {s : State} (hC : C.Ok s) {op : VOp} {d : VReg} (hd : dest op = some d) :
    ∃ x, op.eval s = some (d, x) ∧
      ∀ i < 128, ∀ src, opSrc C op i = some src → x.getLsbD i = src.val s.v := by
  cases op <;> simp only [dest, reduceCtorEq, Option.some.injEq] at hd
  case perm p a d' n m =>
    subst hd
    refine ⟨_, rfl, fun i hi src h => ?_⟩
    obtain ⟨h1, h2, h3⟩ := split_bit a hi
    simp only [opSrc, Option.some.injEq] at h
    subst h
    rw [← h3, getLsbD_perm p a _ _ h1 h2, h3]
    simp only [Src.val]
    change _ = (s.v (if (permLane p (nl a) (i / a.esize)).1 = true then m else n)).getLsbD _
    split <;> rfl
  case shift o a d' n sh =>
    split at hd
    · rename_i ok
      cases hd
      refine ⟨a.map2 (fun w x y => o.eval sh w x y) (s.v d) (s.v n), by simp only [reduceVOpEval, ok, ite_true],
        fun i hi src h => ?_⟩
      obtain ⟨h1, h2, h3⟩ := split_bit a hi
      rw [← h3] at h ⊢
      rw [getLsbD_map2 a _ _ _ h1 h2]
      exact getLsbD_shift s.v h2 h
    · cases hd
  case logic o d' n m =>
    subst hd
    refine ⟨_, rfl, fun i hi src h => ?_⟩
    cases o <;> simp only [opSrc, reduceCtorEq, Option.map_eq_some_iff] at h
    obtain ⟨c, hc, h⟩ := h
    simp only [Consts.get_ok hC hc, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    subst h
    cases c.testBit i <;> simp [Src.val]
  case bsel o d' n m =>
    subst hd
    refine ⟨_, rfl, fun i hi src h => ?_⟩
    cases o <;> simp only [opSrc, reduceCtorEq, Option.map_eq_some_iff] at h
    obtain ⟨c, hc, h⟩ := h
    simp only [VSelOp.eval, Consts.get_ok hC hc, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi,
      decide_true, Bool.true_and]
    subst h
    cases c.testBit i <;> simp [Src.val]
  case tbl d' n m =>
    subst hd
    refine ⟨_, rfl, fun i hi src h => ?_⟩
    simp only [opSrc, Option.map_eq_some_iff] at h
    obtain ⟨c, hc, h⟩ := h
    have h3 : 8 * (i / 8) + i % 8 = i := by omega_using []
    subst h
    conv => lhs; rw [← h3]
    rw [getLsbD_ofVBytes _ (by omega_using [hi]) (by omega_using [])]
    simp only [Consts.get_ok hC hc, byte_const c (show i / 8 < 16 by omega_using [hi])]
    split
    · simp only [Src.val, vbyte, BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega_using [], decide_true, Bool.true_and]
    · simp [Src.val]
  case tblN x len d' n m =>
    split at hd
    · rename_i ok
      cases hd
      refine ⟨_, by simp only [reduceVOpEval, ok, and_self, ite_true]; rfl, fun i hi src h => ?_⟩
      cases x <;> simp only [opSrc, reduceCtorEq, Option.map_eq_some_iff] at h
      obtain ⟨c, hc, h⟩ := h
      have h3 : 8 * (i / 8) + i % 8 = i := by omega_using []
      subst h
      conv => lhs; rw [← h3]
      rw [getLsbD_ofVBytes _ (by omega_using [hi]) (by omega_using [])]
      simp only [Consts.get_ok hC hc, byte_const c (show i / 8 < 16 by omega_using [hi])]
      split
      · simp only [Src.val, tableByte, vbyte, BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega_using [], decide_true,
          Bool.true_and]
      · simp [Src.val]
    · cases hd
  case mul d' n m =>
    subst hd
    refine ⟨_, rfl, fun i hi src h => ?_⟩
    simp only [opSrc, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, h⟩ := h
    obtain ⟨h1, h2, h3⟩ := split_bit .s4 hi
    rw [← h3] at h ⊢
    rw [getLsbD_map2 .s4 _ _ _ h1 h2]
    exact getLsbD_mul s.v (Consts.get_ok hC hc) h2 (show 32 * (i / 32) + 32 ≤ 128 by omega_using [hi]) h
  case mulH o d' n m =>
    cases o <;> simp only [reduceCtorEq, Option.some.injEq] at hd
    subst hd
    refine ⟨ofVHalves fun e => vhalf (s.v n) e * vhalf (s.v m) e, rfl, fun i hi src h => ?_⟩
    simp only [opSrc, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, h⟩ := h
    obtain ⟨h1, h2, h3⟩ := split_bit .h8 hi
    rw [← h3] at h ⊢
    refine (getLsbD_ofVHalves _ h1 h2).trans ?_
    exact getLsbD_mul s.v (Consts.get_ok hC hc) h2 (show 16 * (i / 16) + 16 ≤ 128 by omega_using [hi]) h

/-- Each bit after `ops` is the bit that `trace` says. -/
theorem trace_ok {C : Consts} {ds : List VReg} : ∀ {ops : List VOp} {s : State}, C.Ok s → Writes C ds ops = true →
    WP isa (.block (ops.map .vop)) s fun t => VChg ds s t ∧
      ∀ r, ∀ i < 128, ∀ src, trace C ops r i = some src → (t.v r).getLsbD i = src.val s.v
  | [], s, _, _ => wp_nil ⟨VChg.refl _ _, fun r i _ src h => by cases Option.some.inj h; rfl⟩
  | op :: ops, s, hC, hw => by
    simp only [Writes, List.all_cons, Bool.and_eq_true] at hw
    obtain ⟨h1, h2⟩ := hw
    split at h1
    · rename_i d hd
      simp only [Bool.and_eq_true, List.contains_iff_mem, Option.isNone_iff_eq_none] at h1
      obtain ⟨x, hx, bits⟩ := op_ok hC hd
      rw [List.map_cons]
      refine wp_vop hx fun s1 u => ?_
      have hC1 : C.Ok s1 := fun p hp => by
        rw [u.other p.1 ?_]; · exact hC p hp
        intro e
        have hn := h1.2
        rw [Consts.get, List.lookup_eq_none_iff] at hn
        have := hn p hp
        simp [e] at this
      refine WP.mono (trace_ok hC1 h2) fun t ⟨c, b⟩ => ⟨?_, fun r i hi src h => ?_⟩
      · exact (u.chg.trans c).mono (by
          intro r hr; simp only [List.mem_append, List.mem_singleton] at hr
          rcases hr with rfl | hr
          · exact h1.1
          · exact hr)
      rw [trace] at h
      split at h
      · rename_i r' i' ht
        have := b r i hi _ ht
        rw [this]
        simp only [Src.val]
        split at h
        · rename_i e
          split at h
          · rename_i hi'
            cases Option.some.inj (hd.symm.trans e)
            rw [u.v]
            exact bits i' hi' src h
          · cases h
        · rename_i e
          cases Option.some.inj h
          rw [u.other r' fun e' => e (by rw [hd, e'])]
      · rename_i hz
        cases src with
        | bit r' i' => exact absurd h (hz r' i')
        | zero => exact b r i hi _ h
    · cases h1

end

/-!
# The loop of a codec

What `Codec.code` writes (`code_ok`), from what its `ops` compute of the vectors loaded.
-/

section

open VG VG.AArch64 VG.Proof.MlKem VG.Proof.MlKem.AArch64 VG.Impl.MlKem.AArch64.VecCodec

/-- `t` is `s` but for `x9`, the registers `vs` and the memory. -/
structure Ch (vs : List VReg) (s t : State) : Prop where
  gpr : ∀ r, r ≠ .x9 → t.gpr r = s.gpr r
  v : ∀ r, r ∉ vs → t.v r = s.v r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp

theorem Ch.refl (vs : List VReg) (s : State) : Ch vs s s := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩

theorem Ch.trans {vs vs' ws : List VReg} {a b c : State} (h : Ch vs a b) (h' : Ch vs' b c)
    (hs : ∀ r ∈ vs, r ∈ ws) (hs' : ∀ r ∈ vs', r ∈ ws) : Ch ws a c :=
  ⟨fun r hr => (h'.gpr r hr).trans (h.gpr r hr),
   fun r hr => (h'.v r fun e => hr (hs' r e)).trans (h.v r fun e => hr (hs r e)),
   h'.rd.trans h.rd, h'.wr.trans h.wr, h'.sp.trans h.sp⟩

/-- The offsets that an access can have. -/
def accOk (a : Access) : Bool := a.b != .x9 && Nat.blt a.off 4096 && (a.part == .q || a.off % 4 == 0)

theorem getLsbD_read16 (m : Mem) (a : Addr) {i : Nat} (hi : i < 128) :
    (m.read a 16).getLsbD i = (m (a + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8) := by
  rw [getLsbD_read _ 16 _ _ (by omega_using [hi])]

/-- A load. -/
theorem load_ok {a : Access} {s : State} (ha : accOk a = true)
    (hin : InRegions (s.rd ++ s.wr) (s.gpr a.b + BitVec.ofNat 64 a.off) a.part.bytes) :
    WP isa (.block a.load) s fun t => Ch [a.v] s t ∧ t.mem = s.mem ∧
      ∀ i < 8 * a.part.bytes, (t.v a.v).getLsbD i =
        (s.mem (s.gpr a.b + BitVec.ofNat 64 (a.off + i / 8))).getLsbD (i % 8) := by
  obtain ⟨v, b, off, part⟩ := a
  simp only [accOk, Bool.and_eq_true, bne_iff_ne, Nat.blt_eq, Bool.or_eq_true, beq_iff_eq] at ha
  obtain ⟨⟨hb, h4⟩, hp⟩ := ha
  have hz : ∀ x : Addr, x + BitVec.ofNat 64 0 = x := fun x => BitVec.add_zero x
  cases part
  · have bits : ∀ i < 128, (s.mem.read (s.gpr b + BitVec.ofNat 64 off) 16).getLsbD i =
        (s.mem (s.gpr b + BitVec.ofNat 64 (off + i / 8))).getLsbD (i % 8) := fun i hi => by
      rw [getLsbD_read16 _ _ hi, ptr_add]
    simp only [Access.load]
    split
    · rename_i h16
      refine wp_ldrq ⟨h16, by omega_using [h4]⟩ rfl hin fun t u => wp_nil ⟨⟨fun r _ => by rw [u.gpr], fun r hr =>
        u.other r (by simpa using hr), u.rd, u.wr, u.sp⟩, u.mem, fun i hi => ?_⟩
      rw [u.v]; exact bits i hi
    · refine WP.cons (s' := s.write .x .x9 (s.gpr b + BitVec.ofNat 64 off)) (by simp [reduceExec, h4, State.read]) ?_
      refine wp_ldrq (a := s.gpr b + BitVec.ofNat 64 off) (by decide) (by simp [State.write]) hin fun t u =>
        wp_nil ⟨⟨fun r hr => by rw [u.gpr]; simp [State.write, hr], fun r hr =>
        u.other r (by simpa using hr), u.rd, u.wr, u.sp⟩, u.mem, fun i hi => ?_⟩
      rw [u.v]; exact bits i hi
  · have h0 : off % 4 = 0 := by simpa using hp
    simp only [Access.load]
    refine WP.cons (s' := s.write .w .x9 (s.mem.readW (s.gpr b + BitVec.ofNat 64 off) 32)) ?_ ?_
    · have hin' : InRegions (s.rd ++ s.wr) (s.gpr b + BitVec.ofNat 64 off) 4 := hin
      simp only [reduceExec, addr, Size.bytes, h0, show off < 4096 * 4 by omega_using [h4], and_self, ite_true,
        Option.bind_some, State.load, hin', Option.map_some, Mem.readW]
    refine wp_vop (d := v) rfl fun t u => wp_nil ⟨⟨fun r hr => by rw [u.gpr]; simp [State.write, hr], fun r hr =>
        u.other r (by simpa using hr), u.rd, u.wr, u.sp⟩, u.mem, fun i hi => ?_⟩
    have hi : i < 32 := hi
    rw [u.v]
    have e : ((s.write .w .x9 (s.mem.readW (s.gpr b + BitVec.ofNat 64 off) 32)).gpr .x9).setWidth 32 =
        s.mem.readW (s.gpr b + BitVec.ofNat 64 off) 32 := by simp [State.write, Size.bits]
    simp only [e]
    have := getLsbD_ofVWords (fun _ => s.mem.readW (s.gpr b + BitVec.ofNat 64 off) 32) (k := 0) (by decide) hi
    rw [Nat.mul_zero, Nat.zero_add] at this
    rw [this]
    simp only [Mem.readW, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    rw [getLsbD_read _ 4 _ _ (by omega_using [hi]), ptr_add]

/-- Loads into different registers. -/
theorem loads_ok : ∀ {as : List Access} {s : State}, (∀ a ∈ as, accOk a = true) → (as.map (·.v)).Nodup →
    (∀ a ∈ as, InRegions (s.rd ++ s.wr) (s.gpr a.b + BitVec.ofNat 64 a.off) a.part.bytes) →
    WP isa (.block (as.flatMap Access.load)) s fun t => Ch (as.map (·.v)) s t ∧ t.mem = s.mem ∧
      ∀ a ∈ as, ∀ i < 8 * a.part.bytes, (t.v a.v).getLsbD i =
        (s.mem (s.gpr a.b + BitVec.ofNat 64 (a.off + i / 8))).getLsbD (i % 8)
  | [], s, _, _, _ => wp_nil ⟨Ch.refl _ _, rfl, fun _ h => absurd h List.not_mem_nil⟩
  | a :: as, s, ha, hn, hin => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.flatMap_cons, WP.block_append_iff]
    have ha' := ha a (List.mem_cons_self ..)
    refine WP.mono (load_ok ha' (hin a (List.mem_cons_self ..))) fun s1 ⟨c1, m1, b1⟩ => ?_
    have hb : ∀ x ∈ as, s1.gpr x.b = s.gpr x.b := fun x hx => c1.gpr _ (by
      have := ha x (List.mem_cons_of_mem _ hx)
      simp only [accOk, Bool.and_eq_true, bne_iff_ne] at this
      exact this.1.1)
    refine WP.mono (loads_ok (fun x hx => ha x (List.mem_cons_of_mem _ hx)) hn.2 fun x hx => by
      rw [c1.rd, c1.wr, hb x hx]; exact hin x (List.mem_cons_of_mem _ hx)) fun t ⟨c, m, bs⟩ => ?_
    refine ⟨c1.trans c (by simp) (by intro r hr; exact List.mem_cons_of_mem _ hr), m.trans m1, fun x hx i hi => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [c.v _ hn.1]; exact b1 i hi
    · rw [bs x hx i hi, m1, hb x hx]

/-- The first `t` of the `N` bytes at `p` are `L`'s, and only they have changed since `m₀`. -/
structure Out (m₀ m : Mem) (p : Addr) (N t : Nat) (L : Nat → Byte) : Prop where
  done : ∀ j < t, m (p + BitVec.ofNat 64 j) = L j
  frame : Frame [⟨p, N⟩] m₀ m

/-- `n` bytes stored at byte `u ≤ t`. -/
theorem Out.write {m₀ m : Mem} {p : Addr} {N t u n : Nat} {L : Nat → Byte} (h : Out m₀ m p N t L) (hN : N < 2 ^ 32)
    (hu : u ≤ t) (hn : u + n ≤ N) {x : BitVec (8 * n)} (hx : ∀ j < n, x.extractLsb' (8 * j) 8 = L (u + j)) :
    Out m₀ (m.write (p + BitVec.ofNat 64 u) n x) p N (u + n) L := by
  refine ⟨fun j hj => ?_, h.frame.write (List.mem_singleton_self _) _ (contains_off hn (by omega_using [hN]))⟩
  have d : ((p + BitVec.ofNat 64 j) - (p + BitVec.ofNat 64 u)).toNat =
      if u ≤ j then j - u else 2 ^ 64 + j - u :=
    Offset.sub_toNat' p (by omega_using [hN, hn]) (by omega_using [hN, hj, hn])
  rw [Mem.write, d]
  by_cases c : u ≤ j
  · rw [ite_eq_left c, ite_eq_left (by omega_using [hj, c]), hx _ (by omega_using [hj, c])]
    congr 1; omega_using [c]
  · rw [ite_eq_right c, ite_eq_right (by omega_using [hN, hn])]
    exact h.done j (by omega_using [c, hu])

/-- Where the bytes stored end, if each store starts at or before the end of those before it. -/
def cover (dst : Reg) (nb : Nat) : Nat → List Access → Option Nat
  | e, [] => some e
  | e, a :: as =>
    if a.b = dst ∧ a.off ≤ e ∧ a.off + a.part.bytes ≤ nb ∧ accOk a = true then
      cover dst nb (a.off + a.part.bytes) as else none

/-- A store. -/
theorem store_ok {a : Access} {s : State} {m₀ : Mem} {p : Addr} {N t u : Nat} {L : Nat → Byte} (ha : accOk a = true)
    (h : Out m₀ s.mem p N t L) (hN : N < 2 ^ 32) (hu : u ≤ t) (hn : u + a.part.bytes ≤ N)
    (hp : s.gpr a.b + BitVec.ofNat 64 a.off = p + BitVec.ofNat 64 u)
    (hw : InRegions s.wr (p + BitVec.ofNat 64 u) a.part.bytes)
    (hx : ∀ j < a.part.bytes, vbyte (s.v a.v) j = L (u + j)) :
    WP isa (.block a.store) s fun t => Ch [] s t ∧ Out m₀ t.mem p N (u + a.part.bytes) L := by
  obtain ⟨v, b, off, part⟩ := a
  simp only [accOk, Bool.and_eq_true, bne_iff_ne, Nat.blt_eq, Bool.or_eq_true, beq_iff_eq] at ha
  obtain ⟨⟨hb, h4⟩, hq⟩ := ha
  have hp : s.gpr b + BitVec.ofNat 64 off = p + BitVec.ofNat 64 u := hp
  cases part
  · simp only [Access.store]
    split
    · rename_i h16
      refine wp_strq ⟨h16, by omega_using [h4]⟩ hp hw fun t w => wp_nil ⟨⟨fun r _ => by rw [w.gpr], fun r _ => by rw [w.v],
        w.rd, w.wr, w.sp⟩, ?_⟩
      rw [w.mem]; exact h.write hN hu hn hx
    · refine WP.cons (s' := s.write .x .x9 (s.gpr b + BitVec.ofNat 64 off)) (by simp [reduceExec, h4, State.read]) ?_
      refine wp_strq (a := p + BitVec.ofNat 64 u) (by decide) (by simp [State.write, hp]) hw fun t w =>
        wp_nil ⟨⟨fun r hr => by rw [w.gpr]; simp [State.write, hr], fun r _ => by rw [w.v]; rfl, w.rd, w.wr, w.sp⟩, ?_⟩
      rw [w.mem]; exact h.write hN hu hn hx
  · have h0 : off % 4 = 0 := by simpa using hq
    simp only [Access.store]
    refine WP.cons (s' := s.write .w .x9 (vword (s.v v) 0)) (by simp [reduceExec]; rfl) ?_
    refine WP.cons (s' := { s.write .w .x9 (vword (s.v v) 0) with
      mem := s.mem.writeW (p + BitVec.ofNat 64 u) (vword (s.v v) 0) }) ?_ (wp_nil ⟨⟨fun r hr => by
        simp [State.write, hr], fun r _ => rfl, rfl, rfl, rfl⟩, ?_⟩)
    · have hw' : InRegions s.wr (p + BitVec.ofNat 64 u) 4 := hw
      have e : ((s.write .w .x9 (vword (s.v v) 0)).gpr .x9).setWidth 32 = vword (s.v v) 0 := by
        simp [State.write, Size.bits]
      have e' : (s.write .w .x9 (vword (s.v v) 0)).gpr b = s.gpr b := by simp [State.write, hb]
      simp only [reduceExec, addr, Size.bytes, h0, show off < 4096 * 4 by omega_using [h4], and_self, ite_true, e', hp,
        Option.bind_some, State.store, State.read, Size.bits, e]
      rw [ite_eq_left (show InRegions (s.write .w .x9 (vword (s.v v) 0)).wr (p + BitVec.ofNat 64 u) 4 from hw')]
      rfl
    · refine h.write (n := 4) hN hu hn fun j hj => ?_
      rw [← hx j hj]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [vbyte, vword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
        show 8 * j + i < 32 by omega_using [hi, hj], Nat.mul_zero, Nat.zero_add]

/-- Stores that cover `nb` bytes, from byte `u` of the output. -/
theorem stores_ok {dst : Reg} {nb : Nat} {m₀ : Mem} {p : Addr} {N u : Nat} {L : Nat → Byte} (hN : N < 2 ^ 32)
    (hn : u + nb ≤ N) : ∀ {as : List Access} {e e' : Nat} {s : State}, cover dst nb e as = some e' →
    Out m₀ s.mem p N (u + e) L → s.gpr dst = p + BitVec.ofNat 64 u →
    (∀ o n, o + n ≤ nb → InRegions s.wr (p + BitVec.ofNat 64 (u + o)) n) →
    (∀ a ∈ as, ∀ j < a.part.bytes, vbyte (s.v a.v) j = L (u + a.off + j)) →
    WP isa (.block (as.flatMap Access.store)) s fun t => Ch [] s t ∧ Out m₀ t.mem p N (u + e') L
  | [], e, e', s, hc, h, _, _, _ => by cases Option.some.inj hc; exact wp_nil ⟨Ch.refl _ _, h⟩
  | a :: as, e, e', s, hc, h, hp, hw, hx => by
    rw [cover] at hc
    split at hc
    · rename_i c
      obtain ⟨hb, h1, h2, ha⟩ := c
      rw [List.flatMap_cons, WP.block_append_iff]
      refine WP.mono (store_ok ha h hN (u := u + a.off) (by omega_using [h1]) (by omega_using [hn, h2])
        (by rw [hb, hp, ptr_add]) (hw _ _ h2) (hx a (List.mem_cons_self ..))) fun s1 ⟨c1, o1⟩ => ?_
      rw [Nat.add_assoc] at o1
      have hd : dst ≠ .x9 := by
        rw [← hb]
        simp only [accOk, Bool.and_eq_true, bne_iff_ne] at ha
        exact ha.1.1
      refine WP.mono (stores_ok hN hn hc o1 (by rw [c1.gpr _ hd, hp]) (by rw [c1.wr]; exact hw) fun x hx' j hj => by
        rw [c1.v _ List.not_mem_nil]; exact hx x (List.mem_cons_of_mem _ hx') j hj) fun t ⟨c2, o2⟩ => ⟨?_, o2⟩
      exact c1.trans c2 (fun _ h => h) (fun _ h => h)
    · cases hc

/-- The advance of a pointer. -/
def Codec.step (c : Codec) (r : Reg) : Nat := (c.steps.lookup r).getD 0

/-- The pointers advance. -/
theorem steps_ok : ∀ {ps : List (Reg × Nat)} {s : State}, (ps.map (·.1)).Nodup → (∀ p ∈ ps, p.2 < 4096) →
    WP isa (.block (ps.map fun p => .addImm .x p.1 p.1 p.2)) s fun t => t.v = s.v ∧ t.mem = s.mem ∧ t.rd = s.rd ∧
      t.wr = s.wr ∧ t.sp = s.sp ∧ (∀ r, r ∉ ps.map (·.1) → t.gpr r = s.gpr r) ∧
      ∀ p ∈ ps, t.gpr p.1 = s.gpr p.1 + BitVec.ofNat 64 p.2
  | [], s, _, _ => wp_nil ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ h => absurd h List.not_mem_nil⟩
  | p :: ps, s, hn, hp => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.map_cons]
    refine WP.cons (s' := s.write .x p.1 (s.gpr p.1 + BitVec.ofNat 64 p.2))
      (by simp [reduceExec, hp p (List.mem_cons_self ..), State.read]) ?_
    refine WP.mono (steps_ok hn.2 fun q hq => hp q (List.mem_cons_of_mem _ hq)) fun t ⟨v, m, rd, wr, sp, g, a⟩ => ?_
    refine ⟨v, m, rd, wr, sp, fun r hr => ?_, fun q hq => ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at hr
      rw [g r hr.2]; simp [State.write, hr.1]
    · rcases List.mem_cons.mp hq with rfl | hq
      · rw [g _ hn.1]; simp [State.write]
      · rw [a q hq]
        have : q.1 ≠ p.1 := fun e => hn.1 (e ▸ List.mem_map_of_mem hq)
        simp [State.write, this]

/-- What the loop of `c`, that writes `nb` bytes at `dst` an iteration and the vectors `V`, needs of its
operands. -/
structure Wf (c : Codec) (dst : Reg) (nb : Nat) (V : List VReg) : Prop where
  n : 0 < c.n ∧ c.n < 65536
  loads : ∀ a ∈ c.loads, accOk a = true ∧ a.b ∈ c.steps.map (·.1) ∧ a.off + a.part.bytes ≤ Codec.step c a.b ∧ a.v ∈ V ∧ a.b ≠ dst
  nodup : (c.loads.map (·.v)).Nodup
  consts : ∀ p ∈ c.consts, p.1 ∉ V ∧ p.2 < 2 ^ 128
  cnodup : (c.consts.map (·.1)).Nodup
  cover : cover dst nb 0 c.stores = some nb
  steps : ∀ p ∈ c.steps, p.1 ≠ .x9 ∧ p.1 ≠ .x11 ∧ p.2 < 4096 ∧ Codec.step c p.1 = p.2
  snodup : (c.steps.map (·.1)).Nodup
  dst : (dst, nb) ∈ c.steps
  saved : ∀ r ∈ preservedV, r ∉ V ∧ r ∉ c.consts.map (·.1)

instance (c : Codec) (dst : Reg) (nb : Nat) (V : List VReg) : Decidable (Wf c dst nb V) :=
  decidable_of_iff ((0 < c.n ∧ c.n < 65536) ∧ (∀ a ∈ c.loads, accOk a = true ∧ a.b ∈ c.steps.map (·.1) ∧
      a.off + a.part.bytes ≤ Codec.step c a.b ∧ a.v ∈ V ∧ a.b ≠ dst) ∧ (c.loads.map (·.v)).Nodup ∧
      (∀ p ∈ c.consts, p.1 ∉ V ∧ p.2 < 2 ^ 128) ∧ (c.consts.map (·.1)).Nodup ∧
      VecCodec.cover dst nb 0 c.stores = some nb ∧
      (∀ p ∈ c.steps, p.1 ≠ .x9 ∧ p.1 ≠ .x11 ∧ p.2 < 4096 ∧ Codec.step c p.1 = p.2) ∧
      (c.steps.map (·.1)).Nodup ∧ (dst, nb) ∈ c.steps ∧ ∀ r ∈ preservedV, r ∉ V ∧ r ∉ c.consts.map (·.1))
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩,
     fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩⟩

/-- The vector loaded by `a` in iteration `k`, from the memory `m₀` and the pointers `g` at the start. -/
def Loaded (c : Codec) (m₀ : Mem) (g : Reg → Addr) (k : Nat) (a : Access) (x : BitVec 128) : Prop :=
  ∀ i < 8 * a.part.bytes, x.getLsbD i =
    (m₀ (g a.b + BitVec.ofNat 64 (Codec.step c a.b * k + a.off + i / 8))).getLsbD (i % 8)

/-- What the operands of the loop must be: the bytes at the pointers readable and apart from those at
`dst`, which are writable. -/
structure Mems (c : Codec) (dst : Reg) (nb : Nat) (s : State) : Prop where
  read : ∀ p ∈ c.steps, p.1 ≠ dst → ∀ j n, j + n ≤ p.2 * c.n →
    InRegions (s.rd ++ s.wr) (s.gpr p.1 + BitVec.ofNat 64 j) n
  write : ∀ j n, j + n ≤ nb * c.n → InRegions s.wr (s.gpr dst + BitVec.ofNat 64 j) n
  apart : ∀ p ∈ c.steps, p.1 ≠ dst → (⟨s.gpr p.1, p.2 * c.n⟩ : Region).Disjoint ⟨s.gpr dst, nb * c.n⟩

/-- What `ops` must compute in iteration `k`: the bytes `L` of the output. -/
def OpsOk (c : Codec) (nb : Nat) (V : List VReg) (m₀ : Mem) (g : Reg → Addr) (L : Nat → Byte) : Prop :=
  ∀ k < c.n, ∀ s, Consts.Ok c.consts s → (∀ a ∈ c.loads, Loaded c m₀ g k a (s.v a.v)) →
    WP isa (.block (c.ops.map .vop)) s fun t => VChg V s t ∧
      ∀ a ∈ c.stores, ∀ j < a.part.bytes, vbyte (t.v a.v) j = L (nb * k + a.off + j)

structure Inv (c : Codec) (dst : Reg) (nb : Nat) (V : List VReg) (L : Nat → Byte) (s₀ : State) (k : Nat) (s : State) :
    Prop where
  gpr : ∀ r, r ∉ .x9 :: .x11 :: c.steps.map (·.1) → s.gpr r = s₀.gpr r
  ptr : ∀ p ∈ c.steps, s.gpr p.1 = s₀.gpr p.1 + BitVec.ofNat 64 (p.2 * k)
  count : (s.gpr .x11).toNat = c.n - k
  v : ∀ r, r ∉ V → r ∉ c.consts.map (·.1) → s.v r = s₀.v r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  consts : Consts.Ok c.consts s
  out : Out s₀.mem s.mem (s₀.gpr dst) (nb * c.n) (nb * k) L

/-! ## The constants -/

/-- A constant. -/
theorem vecImm_ok {v : VReg} {c : Nat} (hc : c < 2 ^ 128) (s : State) :
    WP isa (.block (vecImm v c)) s fun t => Ch [v] s t ∧ t.mem = s.mem ∧ t.v v = BitVec.ofNat 128 c := by
  have pair : ofVDwords (BitVec.ofNat 64 (c % 2 ^ 64)) (BitVec.ofNat 64 (c / 2 ^ 64)) = BitVec.ofNat 128 c := by
    apply BitVec.eq_of_toNat_eq
    simp only [ofVDwords, BitVec.toNat_append, BitVec.toNat_ofNat]
    rw [← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide)), Nat.shiftLeft_eq]
    omega_using [hc]
  simp only [vecImm]
  rw [WP.block_append_iff]
  refine WP.mono (movImm_ok s .x9 _) fun s1 ⟨e1, g1, h1⟩ => wp_vop (d := v) rfl fun s2 u2 => ?_
  have c2 : Ch [v] s s2 := ⟨fun r hr => by rw [u2.gpr]; exact g1 r hr, fun r hr => by
    rw [u2.other r (by simpa using hr), h1], by rw [u2.rd, h1], by rw [u2.wr, h1], by rw [u2.sp, h1]⟩
  have m2 : s2.mem = s.mem := by rw [u2.mem, h1]
  have v2 : s2.v v = ofVDwords (BitVec.ofNat 64 (c % 2 ^ 64)) (BitVec.ofNat 64 (c % 2 ^ 64)) := by rw [u2.v, e1]
  split
  · rename_i e
    refine wp_nil ⟨c2, m2, ?_⟩
    rw [v2, ← pair, ← e]
  · rw [WP.block_append_iff]
    refine WP.mono (movImm_ok s2 .x9 _) fun s3 ⟨e3, g3, h3⟩ => wp_vop (d := v) rfl fun s4 u4 => wp_nil ⟨?_, ?_, ?_⟩
    · exact c2.trans (ws := [v]) (vs' := [v]) ⟨fun r hr => by rw [u4.gpr]; exact g3 r hr, fun r hr => by
        rw [u4.other r (by simpa using hr), h3], by rw [u4.rd, h3], by rw [u4.wr, h3], by rw [u4.sp, h3]⟩
        (fun _ h => h) (fun _ h => h)
    · rw [u4.mem, h3]; exact m2
    · rw [u4.v, e3, show s3.v v = s2.v v by rw [h3], v2, ← pair]
      exact setLane_pair_hi _ _ _

theorem consts_ok : ∀ {cs : List (VReg × Nat)} {s : State}, (cs.map (·.1)).Nodup → (∀ p ∈ cs, p.2 < 2 ^ 128) →
    WP isa (.block (cs.flatMap fun p => vecImm p.1 p.2)) s fun t => Ch (cs.map (·.1)) s t ∧ t.mem = s.mem ∧
      Consts.Ok cs t
  | [], s, _, _ => wp_nil ⟨Ch.refl _ _, rfl, fun _ h => absurd h List.not_mem_nil⟩
  | p :: cs, s, hn, hp => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.flatMap_cons, WP.block_append_iff]
    refine WP.mono (vecImm_ok (hp p (List.mem_cons_self ..)) s) fun s1 ⟨c1, m1, e1⟩ => ?_
    refine WP.mono (consts_ok hn.2 fun q hq => hp q (List.mem_cons_of_mem _ hq)) fun t ⟨c, m, o⟩ =>
      ⟨c1.trans c (by simp) (fun r hr => List.mem_cons_of_mem _ hr), m.trans m1, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · rw [c.v _ hn.1, e1]
    · exact o q hq

/-! ## The loop -/

theorem block_le {st k n o b : Nat} (hk : k < n) (h : o + b ≤ st) : st * k + o + b ≤ st * n := by
  have := Nat.mul_le_mul_left st hk
  rw [Nat.mul_succ] at this
  omega_using [this, h]

theorem step_ok {c : Codec} {dst : Reg} {nb : Nat} {V : List VReg} {L : Nat → Byte} {s₀ : State}
    (hc : Wf c dst nb V) (hm : Mems c dst nb s₀) (hN : ∀ p ∈ c.steps, p.2 * c.n < 2 ^ 32)
    (ho : OpsOk c nb V s₀.mem s₀.gpr L) {k : Nat} (hk : k < c.n) {s : State} (h : Inv c dst nb V L s₀ k s) :
    WP isa (.block c.body) s fun t => Inv c dst nb V L s₀ (k + 1) t ∧ ((t.gpr .x11).toNat ≠ 0 ↔ k + 1 ≠ c.n) := by
  have hNd := hN _ hc.dst
  have hbase : ∀ a ∈ c.loads, ∃ p ∈ c.steps, p.1 = a.b ∧ Codec.step c a.b = p.2 := fun a ha => by
    obtain ⟨p, hp, e⟩ := List.mem_map.mp (hc.loads a ha).2.1
    exact ⟨p, hp, e, by rw [← e]; exact (hc.steps p hp).2.2.2⟩
  have hadr : ∀ a ∈ c.loads, ∀ j, s.gpr a.b + BitVec.ofNat 64 (a.off + j) =
      s₀.gpr a.b + BitVec.ofNat 64 (Codec.step c a.b * k + a.off + j) := fun a ha j => by
    obtain ⟨p, hp, e, es⟩ := hbase a ha
    rw [es, ← e, h.ptr p hp, ptr_add, Nat.add_assoc]
  have x9 : ∀ r ∈ c.steps.map (·.1), r ≠ .x9 ∧ r ≠ .x11 := fun r hr => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    exact ⟨(hc.steps p hp).1, (hc.steps p hp).2.1⟩
  have hdst : dst ∈ c.steps.map (·.1) := List.mem_map_of_mem hc.dst
  simp only [Codec.body]
  rw [WP.block_append_iff]
  refine WP.mono (loads_ok (fun a ha => (hc.loads a ha).1) hc.nodup fun a ha => ?_) fun s1 ⟨c1, m1, b1⟩ => ?_
  · obtain ⟨p, hp, e, es⟩ := hbase a ha
    have := hadr a ha 0
    rw [Nat.add_zero, Nat.add_zero] at this
    rw [this, h.rd, h.wr, ← e]
    have hs := (hc.loads a ha).2.2.1
    rw [es] at hs
    rw [e, es, ← e]
    exact hm.read p hp (e ▸ (hc.loads a ha).2.2.2.2) _ _ (block_le hk hs)
  have k1 : Consts.Ok c.consts s1 := fun p hp => by
    rw [c1.v _ fun hx => ?_]
    · exact h.consts p hp
    · obtain ⟨a, ha, e⟩ := List.mem_map.mp hx
      exact (hc.consts p hp).1 (e ▸ (hc.loads a ha).2.2.2.1)
  have l1 : ∀ a ∈ c.loads, Loaded c s₀.mem s₀.gpr k a (s1.v a.v) := fun a ha i hi => by
    obtain ⟨p, hp, e, es⟩ := hbase a ha
    rw [b1 a ha i hi, hadr a ha]
    have hs := (hc.loads a ha).2.2.1
    rw [es] at hs
    have hd := hm.apart p hp (e ▸ (hc.loads a ha).2.2.2.2)
    rw [es, ← e, bytes_frame h.out.frame (len := p.2 * c.n) (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact hd) (Nat.le_of_lt (Nat.lt_trans (hN p hp) (by decide)))]
    have := block_le hk hs
    omega_using [this, hi]
  rw [WP.block_append_iff]
  refine WP.mono (ho k hk s1 k1 l1) fun s2 ⟨c2, b2⟩ => ?_
  rw [WP.block_append_iff]
  have g2 : ∀ r, r ≠ .x9 → s2.gpr r = s.gpr r := fun r hr => by rw [c2.gpr]; exact c1.gpr r hr
  have hle : nb * k + nb ≤ nb * c.n := block_le (o := 0) hk (by omega_using [])
  refine WP.mono (stores_ok (dst := dst) (nb := nb) (m₀ := s₀.mem) (p := s₀.gpr dst) (N := nb * c.n) (u := nb * k)
    (L := L) hNd hle hc.cover (by rw [Nat.add_zero, c2.mem, m1]; exact h.out)
    (by rw [g2 _ (x9 _ hdst).1, h.ptr _ hc.dst]) (fun o n hon => ?_) b2) fun s3 ⟨c3, o3⟩ => ?_
  · rw [c2.wr, c1.wr, h.wr]
    exact hm.write _ _ (block_le hk hon)
  rw [WP.block_append_iff]
  refine WP.mono (steps_ok hc.snodup fun p hp => (hc.steps p hp).2.2.1) fun s4 ⟨v4, m4, rd4, wr4, sp4, g4, p4⟩ => ?_
  have x11 : .x11 ∉ c.steps.map (·.1) := fun hx => (x9 _ hx).2 rfl
  have e4 : s4.gpr .x11 = s.gpr .x11 := by rw [g4 _ x11, c3.gpr _ (by decide), g2 _ (by decide)]
  refine WP.cons (s' := s4.write .x .x11 (s4.gpr .x11 - BitVec.ofNat 64 1)) (by simp [reduceExec, State.read]) (wp_nil ?_)
  have hcnt : (s4.gpr .x11 - BitVec.ofNat 64 1).toNat = c.n - (k + 1) := by
    have := h.count
    have hn := hc.n.2
    rw [e4, BitVec.toNat_sub, this]
    simp only [BitVec.toNat_ofNat]
    omega_using [hk, hn]
  have w11 : (s4.write .x .x11 (s4.gpr .x11 - BitVec.ofNat 64 1)).gpr .x11 = s4.gpr .x11 - BitVec.ofNat 64 1 := by
    simp [State.write]
  have wo : ∀ r, r ≠ .x11 → (s4.write .x .x11 (s4.gpr .x11 - BitVec.ofNat 64 1)).gpr r = s4.gpr r := fun r hr => by
    simp [State.write, hr]
  have vk : ∀ r, r ∉ V → s4.v r = s.v r := fun r hr => by
    rw [v4, c3.v _ List.not_mem_nil, c2.v r hr, c1.v r fun hx => ?_]
    obtain ⟨a, ha, e⟩ := List.mem_map.mp hx
    exact hr (e ▸ (hc.loads a ha).2.2.2.1)
  refine ⟨⟨fun r hr => ?_, fun p hp => ?_, by rw [w11, hcnt], fun r hr hr' => ?_, ?_, ?_, ?_, fun p hp => ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, not_or] at hr
    rw [wo r hr.2.1, g4 r hr.2.2, c3.gpr r hr.1, g2 r hr.1]
    exact h.gpr r (by simp only [List.mem_cons, not_or]; exact hr)
  · have hr := x9 _ (List.mem_map_of_mem hp)
    rw [wo _ hr.2, p4 p hp, c3.gpr _ hr.1, g2 _ hr.1, h.ptr p hp, ptr_add, Nat.mul_succ]
  · exact (vk r hr).trans (h.v r hr hr')
  · exact (rd4.trans (c3.rd.trans (c2.rd.trans c1.rd))).trans h.rd
  · exact (wr4.trans (c3.wr.trans (c2.wr.trans c1.wr))).trans h.wr
  · exact (sp4.trans (c3.sp.trans (c2.sp.trans c1.sp))).trans h.sp
  · exact (vk _ (hc.consts p hp).1).trans (h.consts p hp)
  · show Out s₀.mem s4.mem _ _ _ _
    rw [m4, Nat.mul_succ]; exact o3
  · rw [w11, hcnt]; omega_using [hk]

/-- What a codec does: it writes `L` at `dst`. -/
theorem code_ok {c : Codec} {dst : Reg} {nb : Nat} {V : List VReg} {L : Nat → Byte} {s : State}
    (hc : Wf c dst nb V) (hm : Mems c dst nb s) (hN : ∀ p ∈ c.steps, p.2 * c.n < 2 ^ 32)
    (ho : OpsOk c nb V s.mem s.gpr L) :
    WP isa c.code s fun t => (∀ r, r ∉ .x9 :: .x11 :: c.steps.map (·.1) → t.gpr r = s.gpr r) ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ (∀ r ∈ preservedV, t.v r = s.v r) ∧
      Out s.mem t.mem (s.gpr dst) (nb * c.n) (nb * c.n) L := by
  refine WP.seq (WP.mono (Q := Inv c dst nb V L s 0) ?_ fun s1 h1 =>
    WP.mono (count_loop hc.n.1 (Inv c dst nb V L s) (fun k hk s h => step_ok hc hm hN ho hk h) h1) fun t h =>
      ⟨h.gpr, h.rd, h.wr, h.sp, fun r hr => h.v r (hc.saved r hr).1 (hc.saved r hr).2, h.out⟩)
  simp only [Codec.setup]
  rw [WP.block_append_iff]
  refine WP.mono (consts_ok hc.cnodup fun p hp => (hc.consts p hp).2) fun s1 ⟨c1, m1, k1⟩ => ?_
  refine WP.cons (s' := s1.write .x .x11 ((BitVec.ofNat 16 c.n).setWidth 64)) (by simp [reduceExec]) (wp_nil ?_)
  have wo : ∀ r, r ≠ .x11 → (s1.write .x .x11 ((BitVec.ofNat 16 c.n).setWidth 64)).gpr r = s1.gpr r := fun r hr => by
    simp [State.write, hr]
  refine ⟨fun r hr => ?_, fun p hp => ?_, ?_, fun r _ hr => c1.v r hr, c1.rd, c1.wr, c1.sp, k1, ⟨fun j hj => ?_, ?_⟩⟩
  · simp only [List.mem_cons, not_or] at hr
    rw [wo r hr.2.1, c1.gpr r hr.1]
  · rw [wo _ (hc.steps p hp).2.1, c1.gpr _ (hc.steps p hp).1, Nat.mul_zero]
    exact (BitVec.add_zero _).symm
  · have := hc.n.2
    simp [State.write]
    omega_using [this]
  · exact absurd hj (by rw [Nat.mul_zero]; exact Nat.not_lt_zero j)
  · show Frame _ s.mem s1.mem
    rw [m1]; exact Frame.refl _ _

end

end VG.Proof.MlKem.AArch64.VecCodec
