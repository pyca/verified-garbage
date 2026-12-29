module

public import VerifiedGarbage.Impl.MlKem.AArch64.Ops16
public import VerifiedGarbage.Impl.MlKem.AArch64.VecCodec
public import VerifiedGarbage.Proof.MlKem.AArch64.Coeff16
public import VerifiedGarbage.Proof.MlKem.AArch64.KeccakCall
public import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Arith
public import VerifiedGarbage.Proof.MlKem.AArch64.Vec
public import VerifiedGarbage.Proof.MlKem.AArch64.VecCodec.Loop
public import VerifiedGarbage.Proof.MlKem.Bits
public import VerifiedGarbage.Proof.MlKem.Compress
public import VerifiedGarbage.Proof.MlKem.Mem16Bytes
public import VerifiedGarbage.Spec.MlKem
import VerifiedGarbage.Proof.Framework.AArch64.CallLink
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.AArch64.Common
import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Halves
import VerifiedGarbage.Proof.MlKem.Arith
import VerifiedGarbage.Proof.MlKem.Encode
import VerifiedGarbage.Proof.MlKem.PolyW
public import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

/-! # AArch64 ML-KEM codecs: the vector codecs compute what the specification does -/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.VecCodec

/-!
# The arithmetic of the codecs, a lane at a time

`laneRun` runs operations that act on each halfword by itself on the values that one lane
has in every register, and `lanes_ok` says that this is what the code does to each of the eight
lanes. The formulas of the codecs (`cmpHi_ok`, `cmpLo_ok`, `expand_ok`, `reduce1_ok`) follow
from the kernel's check of every input.
-/

section

open VG VG.AArch64 VG.Proof.MlKem VG.Proof.MlKem.AArch64 VG.Impl.MlKem.AArch64.VecCodec

/-- What a lane holds in each register. -/
abbrev LEnv := VReg → BitVec 16

def LEnv.set (f : LEnv) (d : VReg) (x : BitVec 16) : LEnv := fun r => if r = d then x else f r

/-- Lane `e` of the registers. -/
def env (s : State) (e : Nat) : LEnv := fun r => vhalf (s.v r) e

/-- The register that `op` writes and what a lane of it becomes. -/
def laneOp (op : VOp) (f : LEnv) : Option (VReg × BitVec 16) :=
  match op with
  | .add .h8 d n m => some (d, f n + f m)
  | .sub .h8 d n m => some (d, f n - f m)
  | .shift o .h8 d n sh => if o.ok 16 sh then some (d, o.eval sh 16 (f d) (f n)) else none
  | .mulH o d n m => (o.lane (f d) (f n) (f m)).map fun x => (d, x)
  | .cmp o .h8 d n m => some (d, if o.test (f n) (f m) then BitVec.allOnes 16 else 0)
  | .logic .and d n m => some (d, f n &&& f m)
  | _ => none

/-- The registers that the operations of `laneOp` write. -/
def ldest : VOp → Option VReg
  | .add _ d _ _ | .sub _ d _ _ | .shift _ _ d _ _ | .mulH _ d _ _ | .cmp _ _ d _ _ | .logic _ d _ _ => some d
  | _ => none

def laneRun : List VOp → LEnv → Option LEnv
  | [], f => some f
  | op :: ops, f => (laneOp op f).bind fun p => laneRun ops (f.set p.1 p.2)

/-- The operations write registers of `ds`. -/
def LWrites (ds : List VReg) (ops : List VOp) : Bool :=
  ops.all fun op => match ldest op with
    | some d => ds.contains d
    | none => false

theorem laneOp_ok {op : VOp} {s : State} (h : ∀ e < 8, (laneOp op (env s e)).isSome = true) :
    ∃ d x, op.eval s = some (d, x) ∧ ldest op = some d ∧ ∀ e < 8, laneOp op (env s e) = some (d, vhalf x e) := by
  have h0 := h 0 (by decide)
  unfold laneOp at h0 ⊢
  split at h0
  · exact ⟨_, _, rfl, rfl, fun e he => by simp only [VArr.map2, Ntt16.vhalf_ofVHalves _ he]; rfl⟩
  · exact ⟨_, _, rfl, rfl, fun e he => by simp only [VArr.map2, Ntt16.vhalf_ofVHalves _ he]; rfl⟩
  · rename_i o d n sh
    split at h0
    · rename_i ok
      refine ⟨d, VArr.h8.map2 (fun w x y => o.eval sh w x y) (s.v d) (s.v n), ?_, rfl, fun e he => ?_⟩
      · exact ite_eq_left ok
      · rw [ite_eq_left ok]
        simp only [VArr.map2, Ntt16.vhalf_ofVHalves _ he]; rfl
    · cases h0
  · rename_i o d n m
    have h' : ∀ e < 8, (o.lane (vhalf (s.v d) e) (vhalf (s.v n) e) (vhalf (s.v m) e)).isSome = true := fun e he => by
      have := h e he
      simpa only [laneOp, Option.isSome_map, env] using this
    refine ⟨d, ofVHalves fun e => (o.lane (vhalf (s.v d) e) (vhalf (s.v n) e) (vhalf (s.v m) e)).getD 0, ?_, rfl,
      fun e he => ?_⟩
    · exact ite_eq_left (List.all_eq_true.mpr fun e he => h' e (List.mem_range.mp he))
    · rw [Ntt16.vhalf_ofVHalves _ he]
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h' e he)
      simp only [env, hy, Option.map_some, Option.getD_some]
  · exact ⟨_, _, rfl, rfl, fun e he => by simp only [VArr.map2, Ntt16.vhalf_ofVHalves _ he]; rfl⟩
  · exact ⟨_, _, rfl, rfl, fun e he => by simp only [env, vhalf, BitVec.extractLsb'_and]⟩
  · cases h0

/-- Lane by lane, the code does what `laneRun` says. -/
theorem lanes_ok {ds : List VReg} : ∀ {ops : List VOp} {s : State}, LWrites ds ops = true →
    (∀ e < 8, ∃ g, laneRun ops (env s e) = some g) →
    WP isa (.block (ops.map .vop)) s fun t => VChg ds s t ∧ ∀ e < 8, laneRun ops (env s e) = some (env t e)
  | [], s, _, _ => wp_nil ⟨VChg.refl _ _, fun _ _ => rfl⟩
  | op :: ops, s, hw, h => by
    simp only [LWrites, List.all_cons, Bool.and_eq_true] at hw
    obtain ⟨d, x, ev, hd, hx⟩ := laneOp_ok (op := op) (s := s) fun e he => by
      obtain ⟨g, hg⟩ := h e he
      simp only [laneRun] at hg
      cases ho : laneOp op (env s e) with
      | none => rw [ho] at hg; cases hg
      | some p => rfl
    have hds : d ∈ ds := by
      have := hw.1
      rw [hd] at this
      exact List.contains_iff_mem.mp this
    rw [List.map_cons]
    refine wp_vop (d := d) (x := x) ev fun s1 u => ?_
    have he : ∀ e, env s1 e = (env s e).set d (vhalf x e) := fun e => funext fun r => by
      simp only [env, LEnv.set]
      split
      · rename_i c; rw [c, u.v]
      · rename_i c; rw [u.other r c]
    refine WP.mono (lanes_ok hw.2 fun e hl => ?_) fun t ⟨c, r⟩ => ⟨?_, fun e hl => ?_⟩
    · obtain ⟨g, hg⟩ := h e hl
      rw [laneRun, hx e hl] at hg
      exact ⟨g, by rw [he]; exact hg⟩
    · exact ⟨fun r hr => (c.v r hr).trans (u.other r fun e => hr (e ▸ hds)), c.gpr.trans u.gpr, c.mem.trans u.mem,
        c.rd.trans u.rd, c.wr.trans u.wr, c.sp.trans u.sp⟩
    · rw [laneRun, hx e hl]
      have := r e hl
      rw [he e] at this
      exact this

/-! ## Reasoning about a lane -/

/-- `ops` do not fault on `f`, and end where `Q` holds. -/
def LW (ops : List VOp) (f : LEnv) (Q : LEnv → Prop) : Prop := ∃ g, laneRun ops f = some g ∧ Q g

theorem laneRun_append : ∀ (a b : List VOp) (f : LEnv), laneRun (a ++ b) f = (laneRun a f).bind (laneRun b)
  | [], _, _ => rfl
  | op :: a, b, f => by
    rw [List.cons_append, laneRun, laneRun]
    cases laneOp op f with
    | none => rfl
    | some p => exact laneRun_append a b _

theorem LW.append {a b : List VOp} {f : LEnv} {P Q : LEnv → Prop} (h : LW a f P) (k : ∀ g, P g → LW b g Q) :
    LW (a ++ b) f Q := by
  obtain ⟨g, hg, hp⟩ := h
  obtain ⟨g', hg', hq⟩ := k g hp
  exact ⟨g', by rw [laneRun_append, hg]; exact hg', hq⟩

theorem LW.mono {a : List VOp} {f : LEnv} {P Q : LEnv → Prop} (h : LW a f P) (k : ∀ g, P g → Q g) : LW a f Q := by
  obtain ⟨g, hg, hp⟩ := h
  exact ⟨g, hg, k g hp⟩

theorem LW.of_eq {a : List VOp} {f g : LEnv} {Q : LEnv → Prop} (h : laneRun a f = some g) (q : Q g) : LW a f Q :=
  ⟨g, h, q⟩

theorem LEnv.set_self (f : LEnv) (d : VReg) (x : BitVec 16) : f.set d x d = x := ite_eq_left rfl

theorem LEnv.set_ne (f : LEnv) {d r : VReg} (x : BitVec 16) (h : r ≠ d) : f.set d x r = f r := ite_eq_right h

/-! ## Compression -/

/-- `Compress_d(x mod q)`, a number. -/
def comp (d x : Nat) : Nat := Spec.MlKem.roundDiv (2 ^ d * (x % 3329)) 3329 % 2 ^ d

/-- The least residue of a signed halfword. -/
def res (x : BitVec 16) : Nat := (x.toInt % 3329).toNat

/-- SQDMULH by a constant. -/
theorem sqdmulh_int {a b : BitVec 16} (hb : b ≠ 0x8000#16) :
    sqdmulhHLane false a b = some (BitVec.ofInt 16 (2 * a.toInt * b.toInt / 65536)) := by
  rw [sqdmulhHLane, ite_eq_right fun h => hb h.2, Int.shiftRight_eq_div_pow]
  simp

/-- What `cmpHi` computes. -/
def cmpHiV (d : Nat) (x z : BitVec 16) : BitVec 16 :=
  let t := z.sshiftRight (13 - d)
  t + (1664#16 - (x <<< d) + t * 3329#16) >>> 15

/-- What `cmpHi` computes of `a - q`, plus a multiple of `2ᵈ`, on numbers. -/
def cmpHiN (d a : Nat) : Nat :=
  let t := (161264 * a + 23056) / 65536 / 2 ^ (13 - d)
  (t + (1664 + 65536 * 2 ^ d - a * 2 ^ d + t * 3329) % 65536 / 32768)

/-- What `cmpLo` computes of `a - 2 q`, plus a multiple of `2ᵈ`, on numbers. -/
def cmpLoN (d a : Nat) : Nat := ((40318 * a + 268433668) / 65536 + 2 ^ (10 - d)) / 2 ^ (11 - d)

/-- `v` is `Compress_d` of every number less than `N`, modulo `2ᵈ`. -/
def CompOk (v : Nat → Nat → Nat) (N d : Nat) : Prop := ∀ x < N, v d x % 2 ^ d = comp d x

/-- `Compress_d` without the reduction modulo `q`. -/
theorem comp_eq (d x : Nat) : comp d x = (2 ^ d * x + 1664) / 3329 % 2 ^ d := by
  have h : 2 ^ d * x + 1664 = (2 ^ d * (x % 3329) + 1664) + 3329 * (2 ^ d * (x / 3329)) := by
    rw [Nat.add_right_comm, ← Nat.mul_left_comm, ← Nat.mul_add, Nat.mod_add_div]
  rw [h, Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_mod_self_left, comp, Spec.MlKem.roundDiv]
  generalize 2 ^ d * (x % 3329) = y
  rw [show (2 * y + 3329) / (2 * 3329) = (y + 1664) / 3329 by omega_using []]

/-- An estimate `t` of a quotient `c` that is at most one too small, corrected by the sign of
its remainder. -/
theorem estimate_ok {p a t c b : Nat} (hc : c = (p * a + 1664) / 3329) (h : t = c ∨ t + 1 = c)
    (hb : b = 1664 + 65536 * p - a * p + t * 3329) (hp : a * p ≤ 1664 + 65536 * p) : t + b % 65536 / 32768 = c := by
  rw [Nat.mul_comm a p] at hb hp
  generalize p * a = y at hb hc hp
  omega_using [hc, h, hb, hp]

theorem hi_comp {d : Nat} (hd : d = 5 ∨ d = 10 ∨ d = 11) : CompOk cmpHiN 11340 d := fun a ha => by
  rw [comp_eq]
  refine congrArg (· % 2 ^ d) (estimate_ok rfl ?_ rfl ?_) <;> rcases hd with rfl | rfl | rfl <;>
    simp only [Nat.reducePow, Nat.reduceSub] <;> omega_using [ha]

theorem lo_comp1 : CompOk cmpLoN 14669 1 := fun a ha => by
  rw [comp_eq, cmpLoN]
  simp only [Nat.reducePow, Nat.reduceSub]
  have : ((40318 * a + 268433668) / 65536 + 512) / 1024 = (2 * a + 1664) / 3329 + 4 := by omega_using [ha]
  omega_using [this]

theorem lo_comp4 : CompOk cmpLoN 11340 4 := fun a ha => by
  rw [comp_eq, cmpLoN]
  simp only [Nat.reducePow, Nat.reduceSub]
  obtain ⟨c, hc⟩ : ∃ c, (16 * a + 1664) / 3329 = c := ⟨_, rfl⟩
  have : ((40318 * a + 268433668) / 65536 + 64) / 128 = c + 32 := by
    rcases (show c = 0 ∨ 208 * c ≤ a + 103 by omega_using [hc]) with rfl | h
    · omega_using [hc]
    · rcases Nat.lt_or_ge c 17 with h' | h' <;> omega_using [ha, hc, h, h']
  omega_using [this, hc]

/-- `x + k q` is a number less than `N`. -/
def InR (k N : Nat) (x : BitVec 16) : Prop := ∃ a < N, x.toInt = (a : Int) - 3329 * k

theorem InR.of {k N : Nat} {x : BitVec 16} (h : 0 ≤ x.toInt + 3329 * k) (h' : x.toInt + 3329 * k < N) : InR k N x :=
  ⟨(x.toInt + 3329 * k).toNat, by omega_using [h, h'], by omega_using [h]⟩

theorem comp_res {d k a : Nat} {x : BitVec 16} (h : x.toInt = (a : Int) - 3329 * k) : comp d (res x) = comp d a := by
  have e : res x % 3329 = a % 3329 := by rw [res, h]; omega_using []
  rw [comp, comp, e]

theorem ofInt_sub (a b : Int) : BitVec.ofInt 16 (a - b) = BitVec.ofInt 16 a - BitVec.ofInt 16 b := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_ofInt, ← Int.sub_bmod]

theorem cmpHiV_ok {d : Nat} (hd : CompOk cmpHiN 11340 d) (hd' : 1 ≤ d ∧ d < 12) {x z : BitVec 16}
    (hx : InR 1 11340 x) (hz : z.toInt = 8 * x.toInt * 20158 / 65536) :
    (cmpHiV d x z).toNat % 2 ^ d = comp d (res x) := by
  obtain ⟨a, ha, xa⟩ := hx
  rw [comp_res xa, ← hd _ ha]
  have hz : z.toInt = ((161264 * a + 23056) / 65536 : Nat) - 8192 := by rw [hz, xa]; omega_using []
  simp only [cmpHiV, cmpHiN]
  generalize (161264 * a + 23056) / 65536 = Z at *
  have pd : 2 ^ d * 2 ^ (13 - d) = 8192 := by
    rw [← Nat.pow_add, show d + (13 - d) = 13 by omega_using [hd']]
  have pD : 2 ^ d * 2 ^ (16 - d) = 65536 := by
    rw [← Nat.pow_add, show d + (16 - d) = 16 by omega_using [hd']]
  have t1 : z.sshiftRight (13 - d) = BitVec.ofInt 16 ((Z / 2 ^ (13 - d) : Nat) - (2 ^ d : Nat)) := by
    rw [← BitVec.ofInt_toInt (x := z.sshiftRight (13 - d)), BitVec.toInt_sshiftRight, hz, Int.shiftRight_eq_div_pow,
      show (8192 : Int) = (2 ^ d : Nat) * (2 ^ (13 - d) : Nat) by rw [← Int.natCast_mul, pd]; rfl, Int.sub_mul_ediv_right _ _ (by exact_mod_cast Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))]
    rfl
  have x1 : x <<< d = BitVec.ofInt 16 (((a : Int) - 3329) * (2 ^ d : Nat)) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofInt_mul, ← BitVec.ofInt_toInt (x := x), xa]
    congr 1
    rw [BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_twoPow, BitVec.toNat_ofNat]
  rw [t1, x1]
  generalize Z / 2 ^ (13 - d) = T at *
  generalize 2 ^ d = D at *
  generalize 2 ^ (16 - d) = E at *
  have hD : D ≤ 65536 := by rw [← pD]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h => by rw [h] at pD; cases pD)
  have ha' : a * D ≤ 65536 * D := Nat.mul_le_mul_right _ (by omega_using [ha])
  have u : 1664#16 - BitVec.ofInt 16 (((a : Int) - 3329) * (D : Nat)) + BitVec.ofInt 16 ((T : Int) - (D : Nat)) * 3329#16 =
      BitVec.ofNat 16 (1664 + 65536 * D - a * D + T * 3329) := by
    rw [show 1664#16 = BitVec.ofInt 16 1664 from rfl, show 3329#16 = BitVec.ofInt 16 3329 from rfl, ← BitVec.ofInt_mul,
      ← ofInt_sub, ← BitVec.ofInt_add, ← BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt, Int.sub_mul,
      show ((1664 + 65536 * D - a * D + T * 3329 : Nat) : Int) = 1664 + 65536 * D - (a : Int) * D + T * 3329 by
      rw [← Int.natCast_mul]; omega_using [ha']]
    generalize (a : Int) * (D : Int) = P
    simp only [Nat.reducePow]
    omega_using []
  rw [u]
  generalize 1664 + 65536 * D - a * D + T * 3329 = U
  have c : (BitVec.ofInt 16 ((T : Int) - (D : Nat)) + BitVec.ofNat 16 U >>> 15).toNat =
      (((T : Int) - D + (U % 65536 / 32768 : Nat)) % 65536).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    simp only [Nat.reducePow]
    omega
  rw [c]
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),
    Int.emod_emod_of_dvd _ (show ((D : Nat) : Int) ∣ 65536 from ⟨E, by rw [← Int.natCast_mul, pD]; rfl⟩),
    show (T : Int) - D + (U % 65536 / 32768 : Nat) = (T + U % 65536 / 32768 : Nat) - D by omega_using [], Int.sub_emod_right]
  rfl

theorem cmpLoV_ok {N d : Nat} (hd : CompOk cmpLoN N d) (hd' : d = 1 ∨ d = 4) {x z : BitVec 16}
    (hx : InR 2 N x) (hz : z.toInt = 2 * x.toInt * 20159 / 65536) :
    ((z + BitVec.ofNat 16 (2 ^ (10 - d))) >>> (11 - d)).toNat % 2 ^ d = comp d (res x) := by
  obtain ⟨a, ha, xa⟩ := hx
  rw [comp_res xa, ← hd _ ha]
  have hz : z.toInt = ((40318 * a + 268433668) / 65536 : Nat) - 8192 := by rw [hz, xa]; omega_using []
  simp only [cmpLoN]
  generalize (40318 * a + 268433668) / 65536 = Z at *
  have hz : z.toNat = ((Z : Int) - 8192) % 65536 := by
    have := BitVec.toInt_eq_toNat_cond z
    split at this <;> omega_using [this, hz, z.isLt]
  rcases hd' with rfl | rfl <;>
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceMod]
    omega_using [hz]

/-- `t` holds `Compress_d` of what `x` held, but for the bits above `d`. -/
structure Cmp (d : Nat) (x t : VReg) (ds : List VReg) (f g : LEnv) : Prop where
  val : (g t).toNat % 2 ^ d = comp d (res (f x))
  other : ∀ r, r ∉ ds → g r = f r

/-- SQDMULH by a constant of at most 15 bits does not overflow. -/
theorem sqdmulh_toInt {a b : BitVec 16} (hb : 0 ≤ b.toInt) {z : BitVec 16}
    (hz : z = BitVec.ofInt 16 (2 * a.toInt * b.toInt / 65536)) : z.toInt = 2 * a.toInt * b.toInt / 65536 := by
  have h1 := Ntt16.toInt_lo a
  have h2 := Ntt16.toInt_hi a
  have h3 := Ntt16.toInt_hi b
  have k1 : -32768 * b.toInt ≤ a.toInt * b.toInt := Int.mul_le_mul_of_nonneg_right h1 hb
  have k2 : a.toInt * b.toInt ≤ 32767 * b.toInt := Int.mul_le_mul_of_nonneg_right h2 hb
  rw [hz, BitVec.toInt_ofInt, Int.mul_assoc]
  generalize a.toInt * b.toInt = P at *
  exact Ntt16.bmod_id (by omega_using [k1, h3]) (by omega_using [k2, h3])

theorem cmpHi_ok {d : Nat} (hd : CompOk cmpHiN 11340 d) (hd' : 1 ≤ d ∧ d < 12) {x t u : VReg} {f : LEnv}
    (hr : x ≠ t ∧ x ≠ u ∧ t ≠ u ∧ (∀ r ∈ [VReg.v16, .v17, .v19], r ≠ t ∧ r ≠ u))
    (h16 : f .v16 = 20158#16) (h17 : f .v17 = 3329#16)
    (h19 : f .v19 = 1664#16) (hx : InR 1 11340 (f x)) : LW (cmpHi d x t u) f (Cmp d x t [t, u] f) := by
  obtain ⟨a, b, c, k⟩ := hr
  have k16 := k .v16 (by decide)
  have k17 := k .v17 (by decide)
  have k19 := k .v19 (by decide)
  have x4 : (f x + f x + (f x + f x)).toInt = 4 * (f x).toInt := by
    obtain ⟨n, hn, e⟩ := hx
    have e2 : (f x + f x).toInt = 2 * (f x).toInt := by
      rw [BitVec.toInt_add, Ntt16.bmod_id (by omega_using [hn, e]) (by omega_using [hn, e])]; omega_using []
    rw [BitVec.toInt_add, e2, Ntt16.bmod_id (by omega_using [hn, e]) (by omega_using [hn, e])]; omega_using []
  have hz := sqdmulh_int (a := f x + f x + (f x + f x)) (b := 20158#16) (by decide)
  have e := sqdmulh_toInt (a := f x + f x + (f x + f x)) (b := 20158#16) (by decide) rfl
  generalize BitVec.ofInt 16 (2 * (f x + f x + (f x + f x)).toInt * (20158#16).toInt / 65536) = z at hz e
  rw [x4] at e
  have o1 : VShiftOp.ok .sshr 16 (13 - d) = true := by
    simp only [VShiftOp.ok, Bool.and_eq_true, decide_eq_true_eq]; omega_using [hd']
  have o2 : VShiftOp.ok .shl 16 d = true := by
    simp only [VShiftOp.ok, decide_eq_true_eq]; omega_using [hd']
  have o3 : VShiftOp.ok .usra 16 15 = true := by decide
  simp only [LW, cmpHi, laneRun, laneOp, Option.bind_some, LEnv.set, VMulHOp.lane, h16, h17, h19, hz, a, c, k16,
      k17, k19, ite_true, ite_false, Option.map_some, VShiftOp.eval, o1, o2, o3]
  refine ⟨_, rfl, ?_, fun r hr => ?_⟩
  · rw [LEnv.set_self]
    refine cmpHiV_ok hd hd' hx (z := z) ?_
    rw [e, ← Int.mul_assoc]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [LEnv.set, hr.1, hr.2, ↓reduceIte]

theorem cmpLo_ok {N d : Nat} (hd : CompOk cmpLoN N d) (hd' : d = 1 ∨ d = 4) {x t : VReg} {f : LEnv}
    (hr : ∀ r ∈ [VReg.v16, .v18], r ≠ t) (h16 : f .v16 = 20159#16) (h18 : f .v18 = BitVec.ofNat 16 (2 ^ (10 - d)))
    (hx : InR 2 N (f x)) : LW (cmpLo d x t) f (Cmp d x t [t] f) := by
  have k18 := hr .v18 (by decide)
  have hz := sqdmulh_int (a := f x) (b := 20159#16) (by decide)
  have e := sqdmulh_toInt (a := f x) (b := 20159#16) (by decide) rfl
  generalize BitVec.ofInt 16 (2 * (f x).toInt * (20159#16).toInt / 65536) = z at hz e
  have o1 : VShiftOp.ok .ushr 16 (11 - d) = true := by rcases hd' with rfl | rfl <;> decide
  simp only [LW, cmpLo, laneRun, laneOp, Option.bind_some, LEnv.set, VMulHOp.lane, h16, h18, hz,
      k18, ite_true, ite_false, Option.map_some, VShiftOp.eval, o1]
  refine ⟨_, rfl, ?_, fun r hr => ?_⟩
  · rw [LEnv.set_self]
    exact cmpLoV_ok hd hd' hx e
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [LEnv.set, hr, ↓reduceIte]

/-- `canon` of numbers at most `8 q` in absolute value. -/
theorem canon_ok {x t : VReg} {f : LEnv} (hr : x ≠ t ∧ .v17 ≠ t) (h16 : f .v16 = 20159#16) (h17 : f .v17 = 3329#16)
    (hx : -26632 ≤ (f x).toInt ∧ (f x).toInt ≤ 26632) :
    LW (canon x t) f fun g => (g x).toNat = res (f x) ∧ ∀ r, r ≠ x → r ≠ t → g r = f r := by
  have hz : sqdmulhHLane true (f x) 20159#16 = some (Ntt16.sqr (f x) 20159#16) := by
    rw [sqdmulhHLane, ite_eq_right fun h => absurd h.2 (by decide)]; rfl
  have o1 : VShiftOp.ok .sshr 16 11 = true := by decide
  simp only [LW, canon, laneRun, laneOp, Option.bind_some, LEnv.set, VMulHOp.lane, h16, h17, hz, hr.1, hr.2,
      ite_true, ite_false, Option.map_some, VShiftOp.eval, o1]
  refine ⟨_, rfl, ?_, fun r h1 h2 => by simp only [LEnv.set, h1, h2, ↓reduceIte]⟩
  rw [LEnv.set_self]
  generalize f x = y at *
  have hq : ((Ntt16.sqr y 20159#16).sshiftRight 11).toInt = y.toInt / 3329 := by
    rw [BitVec.toInt_sshiftRight, Ntt16.sqr_bmod, show (20159#16).toInt = 20159 from rfl, Int.shiftRight_eq_div_pow]
    generalize y.toInt = Y at *
    rw [Ntt16.bmod_id (by omega_using [hx]) (by omega_using [hx])]
    show (2 * Y * 20159 + 32768) / 65536 / 2048 = Y / 3329
    omega_using [hx]
  have e : (y - (Ntt16.sqr y 20159#16).sshiftRight 11 * 3329#16).toInt = y.toInt % 3329 := by
    rw [BitVec.toInt_sub, BitVec.toInt_mul, hq, show (3329#16).toInt = 3329 from rfl, Int.sub_bmod, Int.bmod_bmod,
      ← Int.sub_bmod]
    generalize y.toInt = Y at *
    rw [Ntt16.bmod_id (by omega_using []) (by omega_using [])]
    omega_using []
  rw [res, ← e]
  have := BitVec.toInt_eq_toNat_cond (y - (Ntt16.sqr y 20159#16).sshiftRight 11 * 3329#16)
  split at this <;> omega_using [this, e]

/-! ## Decompression and reduction -/

/-- `SQRDMULH` by `q` of `y · 2¹⁵⁻ᵈ` is `Decompress_d(y)`. -/
def decCheck (d : Nat) : Bool :=
  allBelow (2 ^ d) fun y => match sqdmulhHLane true (BitVec.ofNat 16 (2 ^ (15 - d) * y)) 3329#16 with
    | some z => Nat.beq z.toNat (Spec.MlKem.roundDiv (3329 * y) (2 ^ d) % 3329)
    | none => false

theorem decCheck_ok {d : Nat} (h : decCheck d = true) {x : BitVec 16} {y : Nat} (hy : y < 2 ^ d)
    (hx : x.toNat = 2 ^ (15 - d) * y) : ∃ z, sqdmulhHLane true x 3329#16 = some z ∧
      z.toNat = Spec.MlKem.roundDiv (3329 * y) (2 ^ d) % 3329 := by
  have := allBelow_spec h _ hy
  rw [← hx, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  split at this
  · rename_i z e; exact ⟨z, e, Nat.eq_of_beq_eq_true this⟩
  · cases this

theorem dec1 : decCheck 1 = true := by decide +kernel
theorem dec4 : decCheck 4 = true := by decide +kernel
theorem dec5 : decCheck 5 = true := by decide +kernel
theorem dec10 : decCheck 10 = true := by decide +kernel
theorem dec11 : decCheck 11 = true := by decide +kernel

/-- `x` modulo `q`, for `x < 2 q`. -/
theorem reduce1_ok {v t : VReg} {f : LEnv} (hr : v ≠ t ∧ v ≠ .v17) (h17 : f .v17 = 3329#16)
    (hx : (f t).toNat < 6658) :
    LW (reduce1 v t) f fun g => (g v).toNat = (f t).toNat % 3329 ∧ ∀ r, r ≠ v → g r = f r := by
  simp only [LW, reduce1, laneRun, laneOp, Option.bind_some, LEnv.set, h17, Ne.symm hr.1, Ne.symm hr.2, ite_true, ite_false]
  refine ⟨_, rfl, ?_, fun r h => by simp only [LEnv.set, h, ↓reduceIte]⟩
  rw [LEnv.set_self]
  simp only [VCmpOp.test, decide_eq_true_eq]
  split
  · rename_i h
    have h : 3329 ≤ (f t).toNat := h
    rw [BitVec.allOnes_and, BitVec.toNat_sub, show (3329#16).toNat = 3329 from rfl]
    omega_using [h, hx]
  · rename_i h
    have h : ¬ 3329 ≤ (f t).toNat := h
    rw [show (0 : BitVec 16) &&& 3329#16 = 0#16 from rfl, BitVec.sub_zero]
    omega_using [h]

end

/-!
# From the lanes of a codec to ByteEncode and ByteDecode

An iteration of an encoder computes a field in each lane (`Lanes.lean`) and then moves the bits
of the fields to their places in the bytes (`encBits`); a decoder moves them first (`decBits`)
and then computes on them. With the bits in the places that `encBits` and `decBits` check by
evaluation, the bytes are `ByteEncode_d`'s (`enc_ops`), and the lanes `ByteDecode_d`'s
(`dec_ops`).
-/

section

open VG VG.AArch64 VG.Proof.MlKem VG.Proof.MlKem.AArch64 VG.Impl.MlKem.AArch64.VecCodec
open VG.Spec.MlKem (byteEncode)

/-- Bit `8 · off + i` of the bytes that an iteration stores is bit `(8 · off + i) mod d` of lane
`(8 · off + i) / d` of the vectors `R`. -/
def encBits (C : Consts) (ops : List VOp) (stores : List Access) (d : Nat) (R : List VReg) : Bool :=
  stores.all fun a => (List.range (8 * a.part.bytes)).all fun i =>
    let p := 8 * a.off + i
    match trace C ops a.v i with
    | some (.bit r j) => r == R.getD (p / d / 8) .v0 && Nat.beq j (16 * (p / d % 8) + p % d)
    | _ => false

/-- A bit of a vector is a bit of a halfword. -/
theorem half_bit (x : BitVec 128) {e r : Nat} (hr : r < 16) :
    x.getLsbD (16 * e + r) = (vhalf x e).toNat.testBit r := by
  rw [BitVec.testBit_toNat, Ntt16.getLsbD_vhalf _ _ hr]

theorem testBit_eq (x r : Nat) : x.testBit r = decide (x / 2 ^ r % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq

/-- The coefficients of iteration `k` of `N`, of `8 n` each. -/
theorem coeffs_le {k N n : Nat} (hk : k < N) (h : N * n = 32) : 8 * n * k + 8 * n ≤ 256 := by
  have := Nat.mul_le_mul_right n hk
  rw [h, Nat.succ_mul, Nat.mul_comm k] at this
  rw [Nat.mul_assoc]
  omega_using [this]

/-- What the constants of `C` leave in lane `e`. -/
def LConsts (C : Consts) (e : Nat) (f : LEnv) : Prop := ∀ p ∈ C, f p.1 = vhalf (BitVec.ofNat 128 p.2) e

theorem Consts.Ok.lane {C : Consts} {s : State} (h : C.Ok s) (e : Nat) : LConsts C e (env s e) :=
  fun p hp => by rw [env, h p hp]

theorem Consts.Ok.chg {C : Consts} {V : List VReg} {s t : State} (h : C.Ok s) (c : VChg V s t)
    (hV : ∀ p ∈ C, p.1 ∉ V) : C.Ok t := fun p hp => by rw [c.v _ (hV p hp)]; exact h p hp

/-- An encoder's bytes: `F` in the low `d` bits of the lanes of `R` after `pre`, and its bits put in
place by `post`. -/
theorem enc_ops {c : Codec} {n d nb : Nat} {V R : List VReg} {pre post : List VOp} {F : Vector Nat Spec.MlKem.n}
    {m : Mem} {g : Reg → Addr} (hV : ∀ p ∈ c.consts, p.1 ∉ V) (hops : c.ops = pre ++ post)
    (hl : LWrites V pre = true) (hp : Writes c.consts V post = true) (hb : encBits c.consts post c.stores d R = true)
    (hd : 0 < d ∧ d ≤ 16) (hn : 8 * nb = d * (8 * n)) (hcn : c.n * n = 32) (hs : ∀ a ∈ c.stores, a.off + a.part.bytes ≤ nb)
    (hF : ∀ a ∈ F.toList, a < 2 ^ d)
    (hpre : ∀ k < c.n, (∀ a ∈ c.loads, ∃ x, Loaded c m g k a x) → ∀ e < 8, ∀ f, LConsts c.consts e f →
      (∀ a ∈ c.loads, ∃ x, Loaded c m g k a x ∧ f a.v = vhalf x e) →
      LW pre f fun g => ∀ j < n, (g (R.getD j .v0)).toNat % 2 ^ d = F[8 * n * k + 8 * j + e]!) :
    OpsOk c nb V m g fun j => (byteEncode d F)[j]! := by
  intro k hk s hC hL
  have hpre' := fun e he => hpre k hk (fun a ha => ⟨_, hL a ha⟩) e he (env s e) (hC.lane e)
    fun a ha => ⟨_, hL a ha, rfl⟩
  rw [hops, List.map_append, WP.block_append_iff]
  refine WP.mono (lanes_ok hl fun e he => (hpre' e he).imp fun _ h => h.1) fun s1 ⟨c1, r1⟩ => ?_
  have f1 : ∀ e < 8, ∀ j < n, (vhalf (s1.v (R.getD j .v0)) e).toNat % 2 ^ d = F[8 * n * k + 8 * j + e]! := fun e he j hj => by
    obtain ⟨g, hg, h⟩ := hpre' e he
    rw [r1 e he] at hg
    have := h j hj
    rw [← Option.some.inj hg] at this
    exact this
  refine WP.mono (trace_ok (hC.chg c1 hV) hp) fun t ⟨c2, b2⟩ => ⟨?_, fun a ha j hj => ?_⟩
  · exact (c1.trans c2).mono fun r hr => by simpa using hr
  have ha' := hs a ha
  have h16 : a.part.bytes ≤ 16 := by cases a.part <;> decide
  have hkn := coeffs_le hk hcn
  have hnb : nb * k + nb ≤ 32 * d := by
    have := Nat.mul_le_mul_left d hkn
    rw [Nat.mul_add, ← Nat.mul_assoc, ← hn, Nat.mul_assoc] at this
    omega_using [this]
  show _ = (byteEncode d F)[_]!
  rw [byteEncode_getElem hd.1 hF (by omega_using [hnb, ha', hj])]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb'
  have hi : 8 * j + b < 8 * a.part.bytes := by omega_using [hj, hb']
  have hx := List.all_eq_true.mp (List.all_eq_true.mp hb a ha) (8 * j + b) (List.mem_range.mpr hi)
  dsimp only at hx
  generalize hp' : 8 * a.off + (8 * j + b) = p at hx
  have hpn : p / d < 8 * n := Nat.div_lt_of_lt_mul (by rw [← hn]; omega_using [hp', hi, ha'])
  have hpd : p % d < d := Nat.mod_lt _ hd.1
  split at hx
  · rename_i r i ht
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    have hx2 := Nat.eq_of_beq_eq_true hx.2
    have hL : (vbyte (t.v a.v) j).getLsbD b = (t.v a.v).getLsbD (8 * j + b) := by
      rw [vbyte, BitVec.getLsbD_extractLsb', decide_eq_true hb', Bool.true_and]
    rw [hL, b2 _ _ (by omega_using [hi, h16]) _ ht]
    simp only [Src.val]
    rw [hx.1, hx2, half_bit _ (by omega_using [hpd, hd.2])]
    have hv := f1 (p / d % 8) (Nat.mod_lt _ (by decide)) (p / d / 8) (by omega_using [hpn])
    have e1 : ∀ x : Nat, x.testBit (p % d) = (x % 2 ^ d).testBit (p % d) := fun x => by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hpd, Bool.true_and]
    rw [e1, hv, BitVec.getLsbD_ofNat, decide_eq_true hb', Bool.true_and, testBit_eq, testBit_eq,
      Nat.div_div_eq_div_mul (digits _ _), ← Nat.pow_add, digits_bit hd.1 hF]
    have eP : 8 * (nb * k + a.off + j) + b = p + d * (8 * n * k) := by
      rw [← Nat.mul_assoc, ← hn, Nat.mul_assoc]; omega_using [hp']
    have hlt : 8 * n * k + 8 * (p / d / 8) + p / d % 8 < 256 := by omega_using [hkn, hpn]
    rw [eP, Nat.add_mul_div_left _ _ hd.1, Nat.add_mul_mod_self_left,
      show p / d + 8 * n * k = 8 * n * k + 8 * (p / d / 8) + p / d % 8 by omega_using [],
      getElem!_pos F _ hlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [Vector.length_toList]; exact hlt)]
    simp only [Vector.getElem_toList, Option.getD_some]
  · cases hx

/-! ## Decoding -/

/-- Lane `e` of vector `j` of `R` holds field `8 j + e` of the bytes loaded, from bit `sh` on, and
zeros around it. -/
def decBits (C : Consts) (ops : List VOp) (loads : List Access) (d sh : Nat) (R : List VReg) : Bool :=
  (List.range R.length).all fun j => (List.range 8).all fun e => (List.range 16).all fun r =>
    match trace C ops (R.getD j .v0) (16 * e + r) with
    | some .zero => Nat.blt r sh || Nat.ble (sh + d) r
    | some (.bit v i) => Nat.ble sh r && Nat.blt r (sh + d) &&
        loads.any fun a => a.v == v && Nat.blt i (8 * a.part.bytes) &&
          Nat.beq (8 * a.off + i) (d * (8 * j + e) + (r - sh))
    | none => false

kernel_fn trace, encBits, decBits

/-- Field `i` of `d` bits of the bytes at `p`. -/
def fieldAt (m : Mem) (p : Addr) (N d i : Nat) : Nat :=
  digits 8 ((Spec.Sha3.bytesAt m p N).map (·.toNat)) / 2 ^ (d * i) % 2 ^ d

theorem bytes_bit (m : Mem) (p : Addr) {N P : Nat} (h : P < 8 * N) :
    digits 8 ((Spec.Sha3.bytesAt m p N).map (·.toNat)) / 2 ^ P % 2 =
      ((m (p + BitVec.ofNat 64 (P / 8))).getLsbD (P % 8)).toNat := by
  have hb : P / 8 < N := by omega_using [h]
  rw [digits_bit (by decide) (map_bytes_lt _), List.getD_eq_getElem?_getD]
  simp only [Spec.Sha3.bytesAt, List.map_map, List.getElem?_map, List.getElem?_range hb, Option.map_some, Option.getD_some,
    Function.comp_apply]
  rw [← BitVec.testBit_toNat, testBit_eq]
  rcases Nat.mod_two_eq_zero_or_one ((m (p + BitVec.ofNat 64 (P / 8))).toNat / 2 ^ (P % 8)) with h | h <;> rw [h] <;> rfl

/-- A bit of `fieldAt`. -/
theorem fieldAt_bit (m : Mem) (p : Addr) {N d i r : Nat} (hr : r < d) (h : d * i + r < 8 * N) :
    (fieldAt m p N d i).testBit r =
      (m (p + BitVec.ofNat 64 ((d * i + r) / 8))).getLsbD ((d * i + r) % 8) := by
  rw [fieldAt, Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and, testBit_eq, Nat.div_div_eq_div_mul,
    ← Nat.pow_add, bytes_bit m p h]
  cases (m (p + BitVec.ofNat 64 ((d * i + r) / 8))).getLsbD ((d * i + r) % 8) <;> rfl

/-- A byte of a vector is a byte of a halfword. -/
theorem byte_half (x : BitVec 128) {j : Nat} :
    vbyte x j = BitVec.ofNat 8 ((vhalf x (j / 2)).toNat / 256 ^ (j % 2)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [vbyte, BitVec.getLsbD_extractLsb', decide_eq_true hb, Bool.true_and, BitVec.getLsbD_ofNat, decide_eq_true hb,
    Bool.true_and, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.testBit_div_two_pow,
    show 8 * j + b = 16 * (j / 2) + (b + 8 * (j % 2)) by omega_using [], half_bit _ (by omega_using [hb])]

/-- A decoder's vectors: after `pre` the fields are in the lanes of `R`, and `post` computes `G` of
each. -/
theorem dec_ops {c : Codec} {n d sh nb : Nat} {V R : List VReg} {pre post : List VOp} {G : Nat → Nat}
    {m : Mem} {g : Reg → Addr} (hV : ∀ p ∈ c.consts, p.1 ∉ V) (hops : c.ops = pre ++ post)
    (hp : Writes c.consts V pre = true) (hl : LWrites V post = true) (hb : decBits c.consts pre c.loads d sh R = true)
    (hR : R.length = n) (hn : 8 * nb = d * (8 * n)) (hcn : c.n * n = 32) (hsd : sh + d ≤ 16)
    (hs : c.stores = vectors .x1 ([.v0, .v1, .v2, .v3].take n))
    (hld : ∀ a ∈ c.loads, a.b = .x0 ∧ Codec.step c a.b = nb)
    (hpost : ∀ e < 8, ∀ f, LConsts c.consts e f → ∀ y : Nat → Nat, (∀ j, y j < 2 ^ d) →
      (∀ j < n, (f (R.getD j .v0)).toNat = 2 ^ sh * y j) →
      LW post f fun g => ∀ j < n, (g ([VReg.v0, .v1, .v2, .v3].getD j .v0)).toNat = G (y j)) :
    OpsOk c (16 * n) V m g (bytesW16 fun i => G (fieldAt m (g .x0) (32 * d) d i)) := by
  intro k hk s hC hL
  have hkn := coeffs_le hk hcn
  rw [hops, List.map_append, WP.block_append_iff]
  refine WP.mono (trace_ok hC hp) fun s1 ⟨c1, b1⟩ => ?_
  let y (e j : Nat) : Nat := fieldAt m (g .x0) (32 * d) d (8 * n * k + 8 * j + e)
  have f1 : ∀ e < 8, ∀ j < n, (vhalf (s1.v (R.getD j .v0)) e).toNat = 2 ^ sh * y e j := fun e he j hj => by
    refine Nat.eq_of_testBit_eq fun r => ?_
    rw [Nat.testBit_two_pow_mul]
    by_cases hr : r < 16
    · have hx := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hb j (List.mem_range.mpr (hR ▸ hj)))
        e (List.mem_range.mpr he)) r (List.mem_range.mpr hr)
      rw [← half_bit _ hr]
      split at hx
      · rename_i ht
        rw [b1 _ _ (by omega_using [he, hr]) _ ht]
        simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at hx
        simp only [Src.val]
        rcases hx with hx | hx
        · rw [decide_eq_false (by omega_using [hx]), Bool.false_and]
        · have : (y e j).testBit (r - sh) = false := by
            simp only [y, fieldAt]
            rw [Nat.testBit_mod_two_pow, decide_eq_false (by omega_using [hx]), Bool.false_and]
          rw [this, Bool.and_false]
      · rename_i v i ht
        rw [b1 _ _ (by omega_using [he, hr]) _ ht]
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.any_eq_true, beq_iff_eq] at hx
        obtain ⟨⟨h1, h2⟩, a, ha, ⟨rfl, hi⟩, hq⟩ := hx
        have hq := Nat.eq_of_beq_eq_true hq
        have hrd : r - sh < d := by omega_using [h1, h2]
        have hP : d * (8 * n * k + 8 * j + e) + (r - sh) = 8 * (nb * k + a.off) + i := by
          rw [Nat.add_assoc, Nat.mul_add, ← Nat.mul_assoc, ← hn, Nat.mul_assoc]; omega_using [hq]
        have hPN : d * (8 * n * k + 8 * j + e) + (r - sh) < 8 * (32 * d) := by
          have : d * (8 * n * k + 8 * j + e + 1) ≤ d * 256 := Nat.mul_le_mul_left _ (by omega_using [hkn, he, hj])
          rw [Nat.mul_succ] at this
          omega_using [this, hrd]
        simp only [Src.val]
        rw [decide_eq_true h1, Bool.true_and, fieldAt_bit _ _ hrd hPN, hL a ha i hi, (hld a ha).2, (hld a ha).1, hP]
        rw [show (8 * (nb * k + a.off) + i) / 8 = nb * k + a.off + i / 8 by omega_using [],
          show (8 * (nb * k + a.off) + i) % 8 = i % 8 by omega_using []]
      · cases hx
    · have : (y e j).testBit (r - sh) = false := by
        simp only [y, fieldAt]
        rw [Nat.testBit_mod_two_pow, decide_eq_false (by omega_using [hr, hsd]), Bool.false_and]
      rw [this, Bool.and_false, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hr)))]
  have hpost' := fun e he => hpost e he (env s1 e) ((hC.chg c1 hV).lane e) (y e) (fun j => Nat.mod_lt _ (Nat.two_pow_pos d))
    (f1 e he)
  refine WP.mono (lanes_ok hl fun e he => (hpost' e he).imp fun _ h => h.1) fun t ⟨c2, r2⟩ => ⟨?_, fun a ha j hj => ?_⟩
  · exact (c1.trans c2).mono fun r hr => by simpa using hr
  have f2 : ∀ e < 8, ∀ j < n, (vhalf (t.v ([VReg.v0, .v1, .v2, .v3].getD j .v0)) e).toNat = G (y e j) := fun e he j hj => by
    obtain ⟨g, hg, h⟩ := hpost' e he
    rw [r2 e he] at hg
    have := h j hj
    rw [← Option.some.inj hg] at this
    exact this
  rw [hs, vectors] at ha
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  have hi : i < n := by
    have := List.mem_range.mp hi
    rw [List.length_take] at this
    exact Nat.lt_of_lt_of_le this (Nat.min_le_left _ _)
  have hj : j < 16 := hj
  have ev : (List.take n [VReg.v0, .v1, .v2, .v3]).getD i .v0 = [VReg.v0, .v1, .v2, .v3].getD i .v0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hi]
  dsimp only
  rw [ev, byte_half, f2 (j / 2) (by omega_using [hj]) i hi, bytesW16]
  simp only [y]
  have e1 : 16 * n * k = 2 * (8 * n * k) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  rw [show (16 * n * k + 16 * i + j) / 2 = 8 * n * k + 8 * i + j / 2 by omega_using [e1],
    show (16 * n * k + 16 * i + j) % 2 = j % 2 by omega_using [e1]]

end

/-!
# The codecs of polynomials stored with 16 bits

What each codec of `Impl.MlKem.AArch64.VecCodec` writes: `addCompress d`, `subCompress1` and
`encode12` the bytes of a polynomial (`Encoded`), and `decompress d` and `decode12` the
polynomial of some bytes (`Decoded`).
-/

section

open VG VG.AArch64 VG.Proof.MlKem VG.Proof.MlKem.AArch64 VG.Impl.MlKem.AArch64.VecCodec
open VG.Spec.MlKem (Poly compress compressEncode decodeDecompress byteDecode)

/-! ## Vectors of coefficients -/

/-- A lane of a vector loaded from a polynomial. -/
theorem loaded_half {c : Codec} {m : Mem} {g : Reg → Addr} {k n j : Nat} {v : VReg} {b : Reg} {x : BitVec 128}
    (hs : Codec.step c b = 16 * n) (h : Loaded c m g k ⟨v, b, 16 * j, .q⟩ x) {e : Nat} (he : e < 8) :
    vhalf x e = coeffAtW 16 m (g b) (8 * n * k + 8 * j + e) := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  have := h (16 * e + r) (by show _ < 8 * 16; omega_using [he, hr])
  rw [Ntt16.getLsbD_vhalf _ _ hr, this, hs]
  simp only [coeffAtW, Mem.readW, BitVec.getLsbD_setWidth, hr, decide_true, Bool.true_and]
  rw [getLsbD_read _ (16 / 8) _ _ (by omega_using [hr]), ptr_add]
  have e1 : 16 * n * k = 2 * (8 * n * k) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  rw [show 16 * n * k + 16 * j + (16 * e + r) / 8 = 16 / 8 * (8 * n * k + 8 * j + e) + r / 8 by omega_using [e1],
    show (16 * e + r) % 8 = r % 8 by omega_using []]

/-- The constants of 16 bits. -/
theorem half_const {e : Nat} (he : e < 8) {x : Nat} (h : (List.range 8).all (fun e =>
    vhalf (BitVec.ofNat 128 (halves x)) e == BitVec.ofNat 16 x) = true) :
    vhalf (BitVec.ofNat 128 (halves x)) e = BitVec.ofNat 16 x :=
  eq_of_beq (List.all_eq_true.mp h e (List.mem_range.mpr he))

/-! ## Several vectors -/

/-- The registers hold the constants `K`. -/
def Holds (K : List (VReg × BitVec 16)) (f : LEnv) : Prop := ∀ p ∈ K, f p.1 = p.2

/-- The input, output and temporary register of each vector's compression overlap no constant, and
none that the others need. -/
def sepRegs (K : List (VReg × BitVec 16)) : List (VReg × VReg × VReg) → Bool
  | [] => true
  | (x, t, u) :: L => x != t && x != u && t != u && K.all (fun p => p.1 != t && p.1 != u) &&
      L.all (fun p => p.1 != t && p.1 != u && t != p.2.1 && t != p.2.2) && sepRegs K L

theorem cmps_ok {K : List (VReg × BitVec 16)} {d : Nat} {I : BitVec 16 → Prop} {blk : VReg → VReg → VReg → List VOp}
    (hb : ∀ x t u f, x ≠ t → x ≠ u → t ≠ u → (∀ p ∈ K, p.1 ≠ t ∧ p.1 ≠ u) → Holds K f → I (f x) →
      LW (blk x t u) f (Cmp d x t [t, u] f)) :
    ∀ {L : List (VReg × VReg × VReg)} {f : LEnv}, sepRegs K L = true → Holds K f → (∀ p ∈ L, I (f p.1)) →
      LW (L.flatMap fun p => blk p.1 p.2.1 p.2.2) f fun g => (∀ p ∈ L, (g p.2.1).toNat % 2 ^ d = comp d (res (f p.1))) ∧
        ∀ r, (∀ p ∈ L, r ≠ p.2.1 ∧ r ≠ p.2.2) → g r = f r
  | [], f, _, _, _ => LW.of_eq rfl ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
  | (x, t, u) :: L, f, hs, hK, hx => by
    simp only [sepRegs, Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at hs
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, htu⟩, h3⟩, h4⟩, h5⟩ := hs
    rw [List.flatMap_cons]
    refine (hb x t u f h1 h2 htu h3 hK (hx _ (List.mem_cons_self ..))).append fun g1 c => ?_
    have o : ∀ r, r ≠ t → r ≠ u → g1 r = f r := fun r ht hu => c.other r (by simp [ht, hu])
    have hK1 : Holds K g1 := fun p hp => (o _ (h3 p hp).1 (h3 p hp).2).trans (hK p hp)
    have e1 : ∀ p ∈ L, g1 p.1 = f p.1 := fun p hp => o _ (h4 p hp).1.1.1 (h4 p hp).1.1.2
    refine (cmps_ok hb h5 hK1 fun p hp => by rw [e1 p hp]; exact hx p (List.mem_cons_of_mem _ hp)).mono
      fun g ⟨v, w⟩ => ⟨fun p hp => ?_, fun r hr => ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · rw [w t fun p hp => ⟨(h4 p hp).1.2, (h4 p hp).2⟩]; exact c.val
      · rw [v p hp, e1 p hp]
    · rw [w r fun p hp => hr p (List.mem_cons_of_mem _ hp)]
      exact o r (hr _ (List.mem_cons_self ..)).1 (hr _ (List.mem_cons_self ..)).2

/-- The constants of `cmpHi`. -/
def hiK : List (VReg × BitVec 16) := [(.v16, 20158#16), (.v17, 3329#16), (.v19, 1664#16)]

/-- The constants of `cmpLo d`. -/
def loK (d : Nat) : List (VReg × BitVec 16) := [(.v16, 20159#16), (.v18, BitVec.ofNat 16 (2 ^ (10 - d)))]

theorem hi_ok {d : Nat} (hd : CompOk cmpHiN 11340 d) (hd' : 1 ≤ d ∧ d < 12) (x t u : VReg) (f : LEnv)
    (h1 : x ≠ t) (h2 : x ≠ u) (htu : t ≠ u) (h3 : ∀ p ∈ hiK, p.1 ≠ t ∧ p.1 ≠ u) (hK : Holds hiK f) (hx : InR 1 11340 (f x)) :
    LW (cmpHi d x t u) f (Cmp d x t [t, u] f) :=
  cmpHi_ok hd hd' ⟨h1, h2, htu, fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact h3 _ (.head _)
      · exact h3 _ (.tail _ (.head _))
      · exact h3 _ (.tail _ (.tail _ (.head _)))⟩
    (hK _ (.head _)) (hK _ (.tail _ (.head _))) (hK _ (.tail _ (.tail _ (.head _)))) hx

theorem lo_ok {N d : Nat} (hd : CompOk cmpLoN N d) (hd' : d = 1 ∨ d = 4) (x t u : VReg) (f : LEnv)
    (_ : x ≠ t) (_ : x ≠ u) (_ : t ≠ u) (h3 : ∀ p ∈ loK d, p.1 ≠ t ∧ p.1 ≠ u) (hK : Holds (loK d) f) (hx : InR 2 N (f x)) :
    LW (cmpLo d x t) f (Cmp d x t [t, u] f) :=
  (cmpLo_ok hd hd' (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (h3 _ (.head _)).1
      · exact (h3 _ (.tail _ (.head _))).1)
    (hK _ (.head _)) (hK _ (.tail _ (.head _))) hx).mono
    fun _ c => ⟨c.val, fun r hr => c.other r (by simp only [List.mem_cons, not_or] at hr ⊢; exact ⟨hr.1, List.not_mem_nil⟩)⟩

/-! ## Encoders of two polynomials -/

/-- The least residue of `x` is `a`. -/
def IsRep (x : Int) (a : Spec.MlKem.Zq) : Prop := x % 3329 = (a.val : Int)

/-- What a sum or a difference that is compressed may be. -/
def InSum (x : Int) : Prop := -3329 ≤ x ∧ x ≤ 8010

theorem inSum_add {l u l' u' : Int} (hl : -3329 ≤ l + l') (hu : u + u' ≤ 8010) (a b : Int) (h1 : l ≤ a) (h2 : a ≤ u)
    (h3 : l' ≤ b) (h4 : b ≤ u') : InSum (a + b) :=
  ⟨by omega_using [hl, h1, h3], by omega_using [hu, h2, h4]⟩

theorem inSum_sub {l u l' u' : Int} (hl : -3329 ≤ l - u') (hu : u - l' ≤ 8010) (a b : Int) (h1 : l ≤ a) (h2 : a ≤ u)
    (h3 : l' ≤ b) (h4 : b ≤ u') : InSum (a - b) :=
  ⟨by omega_using [hl, h1, h4], by omega_using [hu, h2, h3]⟩

/-- What an encoder of `P` at `x0` and `Q` at `x1` into `N` bytes at `x2` needs, which compresses `h` of
their coefficients: their sum or their difference. The coefficients are signed. -/
structure Enc2 (h : Int → Int → Int) (s : State) (P Q : Poly) (N : Nat) : Prop where
  p : ∀ i < 256, IsRep (coeffAtW 16 s.mem (s.gpr .x0) i).toInt P[i]!
  q : ∀ i < 256, IsRep (coeffAtW 16 s.mem (s.gpr .x1) i).toInt Q[i]!
  rng : ∀ i < 256, InSum (h (coeffAtW 16 s.mem (s.gpr .x0) i).toInt (coeffAtW 16 s.mem (s.gpr .x1) i).toInt)
  read0 : ∀ j n, j + n ≤ 512 → InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 j) n
  read1 : ∀ j n, j + n ≤ 512 → InRegions (s.rd ++ s.wr) (s.gpr .x1 + BitVec.ofNat 64 j) n
  write : ∀ j n, j + n ≤ N → InRegions s.wr (s.gpr .x2 + BitVec.ofNat 64 j) n
  apart0 : (⟨s.gpr .x0, 512⟩ : Region).Disjoint ⟨s.gpr .x2, N⟩
  apart1 : (⟨s.gpr .x1, 512⟩ : Region).Disjoint ⟨s.gpr .x2, N⟩

/-- `t` follows `s` when only the registers `clob` and the bytes at `p`, now `B`, have changed. -/
structure Encoded (clob : List Reg) (s : State) (p : Addr) (B : List Byte) (t : State) : Prop where
  keep : Keep clob s t
  frame : Frame [⟨p, B.length⟩] s.mem t.mem
  bytes : Spec.Sha3.bytesAt t.mem p B.length = B

/-- The registers that the encoders of two polynomials write. -/
abbrev enc2Clob : List Reg := [.x0, .x1, .x2, .x9, .x11]

/-- The vector registers that the codecs write, besides their constants. -/
abbrev codecV : List VReg := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v22, .v23, .v24, .v25, .v26, .v27]

/-- The vectors loaded, of the first polynomial and of the second. -/
def in0 (j : Nat) : VReg := [VReg.v0, .v1, .v2, .v3].getD j .v0
def in1 (j : Nat) : VReg := [VReg.v4, .v5, .v6, .v7].getD j .v0

/-- What `pre` of an encoder must compute: in lane `R j`, `Compress_d` of `h a b`, for coefficients
`a` and `b`. -/
def PreOk (C : Consts) (n d : Nat) (h : Int → Int → Int) (R : List VReg) (pre : List VOp) : Prop :=
  ∀ e < 8, ∀ f, LConsts C e f → (∀ j < n, InSum (h (f (in0 j)).toInt (f (in1 j)).toInt)) →
    LW pre f fun g => ∀ j < n, (g (R.getD j .v0)).toNat % 2 ^ d = comp d (h (f (in0 j)).toInt (f (in1 j)).toInt % 3329).toNat

theorem enc2_ok {n d nb : Nat} {C : Consts} {ops : List VOp} {stores : List Access} {R : List VReg} {pre post : List VOp}
    {h : Int → Int → Int} (hw : Wf (encoder n nb C ops stores) .x2 nb codecV) (hops : ops = pre ++ post)
    (hl : LWrites codecV pre = true) (hp : Writes C codecV post = true) (hb : encBits C post stores d R = true)
    (hn : (n = 2 ∨ n = 4) ∧ nb * 8 = d * (8 * n)) (hd : 0 < d ∧ d ≤ 16) (hs : ∀ a ∈ stores, a.off + a.part.bytes ≤ nb)
    (hpre : PreOk C n d h R pre) {P Q S : Poly}
    (hS : ∀ i < 256, ∀ a b, IsRep a P[i]! → IsRep b Q[i]! → IsRep (h a b) S[i]!) {s : State} (H : Enc2 h s P Q (32 * d)) :
    WP isa (encoder n nb C ops stores).code s (Encoded enc2Clob s (s.gpr .x2) (compressEncode d S)) := by
  have hcn : (encoder n nb C ops stores).n * n = 32 := by rcases hn.1 with rfl | rfl <;> rfl
  have s0 : Codec.step (encoder n nb C ops stores) .x0 = 16 * n := rfl
  have s1 : Codec.step (encoder n nb C ops stores) .x1 = 16 * n := rfl
  have t0 : 16 * n * (encoder n nb C ops stores).n = 512 := by rw [Nat.mul_assoc, Nat.mul_comm n, hcn]
  have t2 : nb * (encoder n nb C ops stores).n = 32 * d := by
    have : 8 * (nb * (encoder n nb C ops stores).n) = 8 * (32 * d) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 8, hn.2, ← Nat.mul_assoc, Nat.mul_assoc _ n, Nat.mul_comm n, hcn]
      omega_using []
    exact Nat.eq_of_mul_eq_mul_left (by decide) this
  have steps : ∀ p ∈ (encoder n nb C ops stores).steps, p = (.x0, 16 * n) ∨ p = (.x1, 16 * n) ∨ p = (.x2, nb) :=
    fun p hp => by simpa [encoder] using hp
  have hm : Mems (encoder n nb C ops stores) .x2 nb s := by
    refine ⟨fun p hp hne j l hl => ?_, fun j l hl => H.write j l (t2 ▸ hl), fun p hp hne => ?_⟩
    · rcases steps p hp with rfl | rfl | rfl
      · exact H.read0 j l (t0 ▸ hl)
      · exact H.read1 j l (t0 ▸ hl)
      · exact absurd rfl hne
    · rcases steps p hp with rfl | rfl | rfl
      · rw [t2, t0]; exact H.apart0
      · rw [t2, t0]; exact H.apart1
      · exact absurd rfl hne
  have hF : ∀ a ∈ (S.map (compress d)).toList, a < 2 ^ d := fun a ha => by
    rw [Vector.toList_map] at ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact compress_lt d x
  have ho := enc_ops (c := encoder n nb C ops stores) (n := n) (F := S.map (compress d)) (m := s.mem) (g := s.gpr)
    (fun p hp => (hw.consts p hp).1) hops hl hp hb hd (by rw [Nat.mul_comm, hn.2]) hcn hs hF
    fun k hk _ e he f hf hL => ?_
  · refine WP.mono (code_ok hw hm (fun p hp => ?_) ho) fun t ⟨g, rd, wr, sp, v, o⟩ => ⟨⟨fun r hr => g r ?_, rd, wr, sp,
      fun r hr => by rw [v r hr]⟩, ?_, ?_⟩
    · rcases steps p hp with rfl | rfl | rfl
      · rw [t0]; decide
      · rw [t0]; decide
      · rw [t2]; omega_using [hd]
    · intro h; apply hr
      simp only [encoder, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h | h | h | h <;> simp [h]
    · rw [compressEncode_length, ← t2]; exact o.frame
    · rw [compressEncode_length]
      refine bytesAt_eq! (compressEncode_length d S) fun j hj => ?_
      exact o.done j (t2 ▸ hj)
  · have mem0 : ∀ j < n, (⟨in0 j, .x0, 16 * j, .q⟩ : Access) ∈ (encoder n nb C ops stores).loads := fun j hj => by
      rcases hn.1 with rfl | rfl
      · match j, hj with
        | 0, _ | 1, _ => simp [encoder, loads2, vectors, in0, List.range_succ]
      · match j, hj with
        | 0, _ | 1, _ | 2, _ | 3, _ => simp [encoder, loads2, vectors, in0, List.range_succ]
    have mem1 : ∀ j < n, (⟨in1 j, .x1, 16 * j, .q⟩ : Access) ∈ (encoder n nb C ops stores).loads := fun j hj => by
      rcases hn.1 with rfl | rfl
      · match j, hj with
        | 0, _ | 1, _ => simp [encoder, loads2, vectors, in1, List.range_succ]
      · match j, hj with
        | 0, _ | 1, _ | 2, _ | 3, _ => simp [encoder, loads2, vectors, in1, List.range_succ]
    have hkn := coeffs_le hk hcn
    have v0 : ∀ j < n, f (in0 j) = coeffAtW 16 s.mem (s.gpr .x0) (8 * n * k + 8 * j + e) := fun j hj => by
      obtain ⟨x, hx, ex⟩ := hL _ (mem0 j hj)
      rw [ex, loaded_half s0 hx he]
    have v1 : ∀ j < n, f (in1 j) = coeffAtW 16 s.mem (s.gpr .x1) (8 * n * k + 8 * j + e) := fun j hj => by
      obtain ⟨x, hx, ex⟩ := hL _ (mem1 j hj)
      rw [ex, loaded_half s1 hx he]
    have hi : ∀ j < n, 8 * n * k + 8 * j + e < 256 := fun j hj => by omega_using [hkn, hj, he]
    refine (hpre e he f hf fun j hj => by rw [v0 j hj, v1 j hj]; exact H.rng _ (hi j hj)).mono fun g hg j hj => ?_
    have hi := hi j hj
    rw [hg j hj, v0 j hj, v1 j hj, hS _ hi _ _ (H.p _ hi) (H.q _ hi), Int.toNat_natCast, getElem!_pos (S.map (compress d)) _ hi,
      Vector.getElem_map, comp, Nat.mod_eq_of_lt (Fin.isLt _), compress, getElem!_pos S _ hi]

/-- `pre` as `mid`, which puts `h a b` or what is congruent to it in the first polynomial's vectors, and
compressions, of numbers in `I`. -/
theorem preOk {C : Consts} {n d : Nat} {h : Int → Int → Int} {R : List VReg} {mid : List VOp} {I : BitVec 16 → Prop}
    {K : List (VReg × BitVec 16)} {blk : VReg → VReg → VReg → List VOp} {L : List (VReg × VReg × VReg)}
    (hK : ∀ e < 8, ∀ f, LConsts C e f → Holds K f)
    (hmid : ∀ e < 8, ∀ f, LConsts C e f → (∀ j < n, InSum (h (f (in0 j)).toInt (f (in1 j)).toInt)) →
      LW mid f fun g => (∀ j < n, res (g (in0 j)) = (h (f (in0 j)).toInt (f (in1 j)).toInt % 3329).toNat ∧ I (g (in0 j))) ∧
        ∀ p ∈ K, g p.1 = f p.1)
    (hb : ∀ x t u f, x ≠ t → x ≠ u → t ≠ u → (∀ p ∈ K, p.1 ≠ t ∧ p.1 ≠ u) → Holds K f → I (f x) →
      LW (blk x t u) f (Cmp d x t [t, u] f))
    (hs : sepRegs K L = true)
    (h1 : ((List.range n).all fun j => L.any fun p => p.1 == in0 j && p.2.1 == R.getD j .v0) = true)
    (h2 : (L.all fun p => (List.range n).any fun j => p.1 == in0 j) = true) :
    PreOk C n d h R (mid ++ L.flatMap fun p => blk p.1 p.2.1 p.2.2) := by
  intro e he f hf hx
  refine (hmid e he f hf hx).append fun g ⟨v, k⟩ => ?_
  refine (cmps_ok hb hs (fun p hp => (k p hp).trans (hK e he f hf p hp)) fun p hp => ?_).mono fun g' ⟨w, _⟩ j hj => ?_
  · obtain ⟨j, hj, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp h2 p hp)
    rw [eq_of_beq e]
    exact (v j (List.mem_range.mp hj)).2
  · obtain ⟨p, hp, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp h1 j (List.mem_range.mpr hj))
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    rw [← e.2, w p hp, e.1, (v j hj).1]

theorem sums2_ok (f : LEnv) : LW (sums 2) f fun g => (∀ j < 2, g (in0 j) = f (in0 j) + f (in1 j)) ∧
    ∀ r, r ∉ [VReg.v0, .v1, .v2, .v3] → g r = f r := by
  refine LW.of_eq (g := (f.set .v0 (f .v0 + f .v4)).set .v1 (f .v1 + f .v5)) rfl ⟨fun j hj => ?_, fun r hr => ?_⟩
  · match j, hj with
    | 0, _ | 1, _ => rfl
  · simp only [List.mem_cons, not_or] at hr
    rw [LEnv.set_ne _ _ hr.2.1, LEnv.set_ne _ _ hr.1]

theorem sums4_ok (f : LEnv) : LW (sums 4) f fun g => (∀ j < 4, g (in0 j) = f (in0 j) + f (in1 j)) ∧
    ∀ r, r ∉ [VReg.v0, .v1, .v2, .v3] → g r = f r := by
  refine LW.of_eq (g := (((f.set .v0 (f .v0 + f .v4)).set .v1 (f .v1 + f .v5)).set .v2 (f .v2 + f .v6)).set .v3
    (f .v3 + f .v7)) rfl ⟨fun j hj => ?_, fun r hr => ?_⟩
  · match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  · simp only [List.mem_cons, not_or] at hr
    rw [LEnv.set_ne _ _ hr.2.2.2.1, LEnv.set_ne _ _ hr.2.2.1, LEnv.set_ne _ _ hr.2.1, LEnv.set_ne _ _ hr.1]

/-- A sum that may be compressed does not overflow. -/
theorem add_lanes {x y : BitVec 16} (h : InSum (x.toInt + y.toInt)) : (x + y).toInt = x.toInt + y.toInt := by
  rw [BitVec.toInt_add, Ntt16.bmod_id (by omega_using [h.1]) (by omega_using [h.2])]

theorem sub_lanes {x y : BitVec 16} (h : InSum (x.toInt - y.toInt)) : (x - y).toInt = x.toInt - y.toInt := by
  rw [BitVec.toInt_sub, Ntt16.bmod_id (by omega_using [h.1]) (by omega_using [h.2])]

/-- The sum of two polynomials' coefficients. -/
theorem add_val (P Q : Poly) : ∀ i < 256, ∀ a b, IsRep a P[i]! → IsRep b Q[i]! → IsRep (a + b) (Spec.MlKem.add P Q)[i]! :=
  fun i hi a b ha hb => by
    have := Ntt16.val_add_nat P[i]! Q[i]!
    simp only [IsRep] at *
    rw [add_get _ _ hi]
    omega_using [this, ha, hb]

theorem sub_val (P Q : Poly) : ∀ i < 256, ∀ a b, IsRep a P[i]! → IsRep b Q[i]! → IsRep (a - b) (Spec.MlKem.sub P Q)[i]! :=
  fun i hi a b ha hb => by
    have := Ntt16.val_sub_nat P[i]! Q[i]!
    have := Ntt16.val_lt_int Q[i]!
    simp only [IsRep] at *
    rw [sub_get _ _ hi]
    omega

/-- The registers of `addCompress d`'s compressions, for two vectors and for four. -/
def cmps2 : List (VReg × VReg × VReg) := [(.v0, .v22, .v24), (.v1, .v23, .v25)]
def cmps4 : List (VReg × VReg × VReg) := cmps2 ++ [(.v2, .v24, .v26), (.v3, .v25, .v26)]

/-- The constants `C` put `K` in every lane. -/
def holds (C : Consts) (K : List (VReg × BitVec 16)) : Bool :=
  K.all fun p => C.any fun q => q.1 == p.1 && (List.range 8).all fun e => vhalf (BitVec.ofNat 128 q.2) e == p.2

theorem holds_ok {C : Consts} {K : List (VReg × BitVec 16)} (h : holds C K = true) :
    ∀ e < 8, ∀ f, LConsts C e f → Holds K f := fun e he f hf p hp => by
  obtain ⟨q, hq, hh⟩ := List.any_eq_true.mp (List.all_eq_true.mp h p hp)
  simp only [Bool.and_eq_true, beq_iff_eq] at hh
  rw [← hh.1, hf q hq]
  exact eq_of_beq (List.all_eq_true.mp hh.2 e (List.mem_range.mpr he))

theorem sums_mid {n : Nat} (hn : n = 2 ∨ n = 4) {K : List (VReg × BitVec 16)}
    (hK : ∀ p ∈ K, p.1 ∉ [VReg.v0, .v1, .v2, .v3]) (f : LEnv)
    (hx : ∀ j < n, InSum ((f (in0 j)).toInt + (f (in1 j)).toInt)) :
    LW (sums n) f fun g => (∀ j < n, res (g (in0 j)) = (((f (in0 j)).toInt + (f (in1 j)).toInt) % 3329).toNat ∧
      InR 1 11340 (g (in0 j))) ∧ ∀ p ∈ K, g p.1 = f p.1 := by
  have : LW (sums n) f fun g => (∀ j < n, g (in0 j) = f (in0 j) + f (in1 j)) ∧
      ∀ r, r ∉ [VReg.v0, .v1, .v2, .v3] → g r = f r := by
    rcases hn with rfl | rfl
    · exact sums2_ok f
    · exact sums4_ok f
  refine this.mono fun g ⟨v, w⟩ => ⟨fun j hj => ?_, fun p hp => w _ (hK p hp)⟩
  have a := add_lanes (hx j hj)
  obtain ⟨h1, h2⟩ := hx j hj
  rw [v j hj, res, a]
  exact ⟨rfl, .of (by rw [a]; omega_using [h1]) (by rw [a]; omega_using [h2])⟩

theorem subQ_ok (f : LEnv) : LW subQ f fun g => (∀ j < 4, g (in0 j) = f (in0 j) - f .v17) ∧
    ∀ r, r ∉ [VReg.v0, .v1, .v2, .v3] → g r = f r := by
  refine LW.of_eq (g := (((f.set .v0 (f .v0 - f .v17)).set .v1 (f .v1 - f .v17)).set .v2 (f .v2 - f .v17)).set .v3
    (f .v3 - f .v17)) rfl ⟨fun j hj => ?_, fun r hr => ?_⟩
  · match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  · simp only [List.mem_cons, not_or] at hr
    rw [LEnv.set_ne _ _ hr.2.2.2.1, LEnv.set_ne _ _ hr.2.2.1, LEnv.set_ne _ _ hr.2.1, LEnv.set_ne _ _ hr.1]

/-- The sums less `q`, whose compression with `cmpLo 4` is exact. -/
theorem sumsQ_mid (f : LEnv) (h17 : f .v17 = 3329#16) (hx : ∀ j < 4, InSum ((f (in0 j)).toInt + (f (in1 j)).toInt)) :
    LW (sums 4 ++ subQ) f fun g => (∀ j < 4, res (g (in0 j)) = (((f (in0 j)).toInt + (f (in1 j)).toInt) % 3329).toNat ∧
      InR 2 11340 (g (in0 j))) ∧ ∀ p ∈ loK 4, g p.1 = f p.1 := by
  refine (sums4_ok f).append fun g ⟨v, w⟩ => (subQ_ok g).mono fun g' ⟨v', w'⟩ => ⟨fun j hj => ?_, fun p hp => ?_⟩
  · have a := add_lanes (hx j hj)
    obtain ⟨h1, h2⟩ := hx j hj
    have b : (f (in0 j) + f (in1 j) - 3329#16).toInt = (f (in0 j)).toInt + (f (in1 j)).toInt - 3329 := by
      rw [BitVec.toInt_sub, a, show (3329#16).toInt = 3329 from rfl,
        Ntt16.bmod_id (by omega_using [h1]) (by omega_using [h2])]
    rw [v' j hj, v j hj, w _ (by decide), h17, res, b]
    exact ⟨by omega_using [], .of (by rw [b]; omega_using [h1]) (by rw [b]; omega_using [h2])⟩
  · simp only [loK, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact (w' _ (by decide)).trans (w _ (by decide))

theorem addCompress_ok {d : Nat} (hd : d = 4 ∨ d = 5 ∨ d = 10 ∨ d = 11) {P Q : Poly} {s : State}
    (H : Enc2 (· + ·) s P Q (32 * d)) : WP isa (addCompress d).code s
      (Encoded enc2Clob s (s.gpr .x2) (compressEncode d (Spec.MlKem.add P Q))) := by
  rcases hd with rfl | rfl | rfl | rfl
  · exact enc2_ok (n := 4) (d := 4) (nb := 16) (R := [.v22, .v23, .v24, .v25]) (h := (· + ·)) (by lit_decide)
      (pre := (sums 4 ++ subQ) ++ ([(.v0, .v22, .v27), (.v1, .v23, .v27), (.v2, .v24, .v27), (.v3, .v25, .v27)] :
        List (VReg × VReg × VReg)).flatMap fun p => cmpLo 4 p.1 p.2.1) rfl
      (by lit_decide) (by lit_decide) (by lit_decide) (by decide) (by decide) (by decide)
      (preOk (blk := fun x t _ => cmpLo 4 x t) (holds_ok (K := loK 4) (by lit_decide))
        (fun e he f hf hx => sumsQ_mid f (holds_ok (K := [(.v17, 3329#16)]) (by lit_decide) e he f hf _ (.head _)) hx)
        (lo_ok lo_comp4 (.inr rfl)) (by lit_decide) (by lit_decide) (by lit_decide)) (add_val P Q) H
  · exact enc2_ok (n := 4) (d := 5) (nb := 20) (R := [.v22, .v23, .v24, .v25]) (h := (· + ·)) (by lit_decide)
      (pre := sums 4 ++ cmps4.flatMap fun p => cmpHi 5 p.1 p.2.1 p.2.2) rfl
      (by lit_decide) (by lit_decide) (by lit_decide) (by decide) (by decide) (by decide)
      (preOk (holds_ok (K := hiK) (by lit_decide))
        (fun _ _ f _ hx => sums_mid (.inr rfl) (by decide) f hx) (hi_ok (hi_comp (by decide)) (by decide)) (by lit_decide)
        (by lit_decide) (by lit_decide)) (add_val P Q) H
  · exact enc2_ok (n := 2) (d := 10) (nb := 20) (R := [.v22, .v23]) (h := (· + ·)) (by lit_decide)
      (pre := sums 2 ++ cmps2.flatMap fun p => cmpHi 10 p.1 p.2.1 p.2.2) rfl
      (by lit_decide) (by lit_decide) (by lit_decide) (by decide) (by decide) (by decide)
      (preOk (holds_ok (K := hiK) (by lit_decide))
        (fun _ _ f _ hx => sums_mid (.inl rfl) (by decide) f hx) (hi_ok (hi_comp (by decide)) (by decide)) (by lit_decide)
        (by lit_decide) (by lit_decide)) (add_val P Q) H
  · exact enc2_ok (n := 2) (d := 11) (nb := 22) (R := [.v22, .v23]) (h := (· + ·)) (by lit_decide)
      (pre := sums 2 ++ cmps2.flatMap fun p => cmpHi 11 p.1 p.2.1 p.2.2) rfl
      (by lit_decide) (by lit_decide) (by lit_decide) (by decide) (by decide) (by decide)
      (preOk (holds_ok (K := hiK) (by lit_decide))
        (fun _ _ f _ hx => sums_mid (.inl rfl) (by decide) f hx) (hi_ok (hi_comp (by decide)) (by decide)) (by lit_decide)
        (by lit_decide) (by lit_decide)) (add_val P Q) H

theorem diffs_mid (f : LEnv) (hx : ∀ j < 4, InSum ((f (in0 j)).toInt - (f (in1 j)).toInt)) :
    LW diffs f fun g => (∀ j < 4, res (g (in0 j)) = (((f (in0 j)).toInt - (f (in1 j)).toInt) % 3329).toNat ∧
      InR 2 14669 (g (in0 j))) ∧ ∀ p ∈ loK 1, g p.1 = f p.1 := by
  refine LW.of_eq (g := (((f.set .v0 (f .v0 - f .v4)).set .v1 (f .v1 - f .v5)).set .v2 (f .v2 - f .v6)).set .v3
    (f .v3 - f .v7)) rfl ⟨fun j hj => ?_, fun p hp => ?_⟩
  · have a := sub_lanes (hx j hj)
    obtain ⟨h1, h2⟩ := hx j hj
    have : res (f (in0 j) - f (in1 j)) = (((f (in0 j)).toInt - (f (in1 j)).toInt) % 3329).toNat ∧
        InR 2 14669 (f (in0 j) - f (in1 j)) := by
      rw [res, a]
      exact ⟨rfl, .of (by rw [a]; omega_using [h1]) (by rw [a]; omega_using [h2])⟩
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ => exact this
  · simp only [loK, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl

/-- `Compress₁` of a difference. -/
theorem subCompress1_ok {P Q : Poly} {s : State} (H : Enc2 (· - ·) s P Q 32) : WP isa subCompress1.code s
    (Encoded enc2Clob s (s.gpr .x2) (compressEncode 1 (Spec.MlKem.sub P Q))) :=
  enc2_ok (n := 4) (d := 1) (nb := 4) (R := [.v22, .v23, .v24, .v25]) (h := (· - ·)) (by lit_decide)
    (pre := diffs ++ ([(.v0, .v22, .v27), (.v1, .v23, .v27), (.v2, .v24, .v27), (.v3, .v25, .v27)] :
      List (VReg × VReg × VReg)).flatMap fun p => cmpLo 1 p.1 p.2.1) rfl
    (by lit_decide) (by lit_decide) (by lit_decide) (by decide) (by decide) (by decide)
    (preOk (blk := fun x t _ => cmpLo 1 x t) (holds_ok (K := loK 1) (by lit_decide))
      (fun _ _ f _ hx => diffs_mid f hx)
      (lo_ok lo_comp1 (.inl rfl)) (by lit_decide) (by lit_decide) (by lit_decide)) (sub_val P Q) H

/-! ## Codecs of one operand -/

/-- What a codec of the `M` bytes at `x0` into `N` bytes at `x1` needs. -/
structure Op1 (s : State) (M N : Nat) : Prop where
  read : ∀ j n, j + n ≤ M → InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 j) n
  write : ∀ j n, j + n ≤ N → InRegions s.wr (s.gpr .x1 + BitVec.ofNat 64 j) n
  apart : (⟨s.gpr .x0, M⟩ : Region).Disjoint ⟨s.gpr .x1, N⟩

/-- The registers that the codecs of one operand write. -/
abbrev op1Clob : List Reg := [.x0, .x1, .x9, .x11]

/-- The loop of a codec from `x0` to `x1`. -/
theorem op1_ok {V : List VReg} {c : Codec} {M N na nb : Nat} {L : Nat → Byte} {s : State} (hw : Wf c .x1 nb V)
    (hs : c.steps = [(.x0, na), (.x1, nb)]) (hM : na * c.n = M) (hN : nb * c.n = N) (h32 : M < 2 ^ 32 ∧ N < 2 ^ 32)
    (H : Op1 s M N) (ho : OpsOk c nb V s.mem s.gpr L) :
    WP isa c.code s fun t => Keep op1Clob s t ∧ Out s.mem t.mem (s.gpr .x1) N N L := by
  subst hM hN
  have steps : ∀ p ∈ c.steps, p = (.x0, na) ∨ p = (.x1, nb) := fun p hp => by simpa [hs] using hp
  have hm : Mems c .x1 nb s := by
    refine ⟨fun p hp hne j l hl => ?_, H.write, fun p hp hne => ?_⟩
    · rcases steps p hp with rfl | rfl
      · exact H.read j l hl
      · exact absurd rfl hne
    · rcases steps p hp with rfl | rfl
      · exact H.apart
      · exact absurd rfl hne
  refine WP.mono (code_ok hw hm (fun p hp => ?_) ho) fun t ⟨g, rd, wr, sp, v, o⟩ => ⟨⟨fun r hr => g r ?_, rd, wr, sp,
    fun r hr => by rw [v r hr]⟩, o⟩
  · rcases steps p hp with rfl | rfl
    · exact h32.1
    · exact h32.2
  · intro h; apply hr
    rw [hs] at h
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rcases h with h | h | h | h <;> simp [h]

/-- `ByteEncode₁₂`, of signed coefficients. -/
theorem encode12_ok {P : Poly} {s : State} (hP : PolyIsS (-26632) 26632 s.mem (s.gpr .x0) P) (H : Op1 s 512 384) :
    WP isa encode12.code s (Encoded op1Clob s (s.gpr .x1) (Spec.MlKem.encode12 P)) := by
  have hF : ∀ a ∈ (P.map Fin.val).toList, a < 2 ^ 12 := fun a ha => by
    rw [Vector.toList_map] at ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact Nat.lt_trans x.isLt (by decide)
  have hw : Wf encode12 .x1 24 codecV := by lit_decide
  have ho := enc_ops (c := encode12) (n := 2) (d := 12) (nb := 24) (V := codecV) (R := [.v0, .v1])
    (pre := canon .v0 .v4 ++ canon .v1 .v5) (post := encode12.ops.drop 6) (F := P.map Fin.val) (m := s.mem) (g := s.gpr)
    (fun p hp => (hw.consts p hp).1) rfl (by lit_decide) (by lit_decide) (by lit_decide) (by decide) (by decide) rfl
    (by decide) hF fun k hk _ e he f hf hL => ?_
  · refine WP.mono (op1_ok hw rfl rfl rfl (by decide) H ho) fun t ⟨k, o⟩ => ⟨k, ?_, ?_⟩
    · rw [encode12_length]; exact o.frame
    · rw [encode12_length]
      exact bytesAt_eq! (encode12_length P) fun j hj => o.done j hj
  · have hkn := coeffs_le (n := 2) hk rfl
    have hj : ∀ j < 2, -26632 ≤ (f ([VReg.v0, .v1].getD j .v0)).toInt ∧ (f ([VReg.v0, .v1].getD j .v0)).toInt ≤ 26632 ∧
        res (f ([VReg.v0, .v1].getD j .v0)) % 2 ^ 12 = (P.map Fin.val)[8 * 2 * k + 8 * j + e]! := fun j hj => by
      have ha : (⟨[VReg.v0, .v1].getD j .v0, .x0, 16 * j, .q⟩ : Access) ∈ encode12.loads := by
        match j, hj with
        | 0, _ | 1, _ => simp [encode12, vectors, List.range_succ]
      obtain ⟨x, hx, ex⟩ := hL _ ha
      have hi : 8 * 2 * k + 8 * j + e < 256 := by omega_using [hkn, hj, he]
      dsimp only at ex
      obtain ⟨h1, h2, h3⟩ := hP _ hi
      rw [ex, loaded_half (n := 2) rfl hx he]
      refine ⟨h1, h2, ?_⟩
      rw [res, h3, Int.toNat_natCast, getElem!_pos (P.map Fin.val) _ hi, Vector.getElem_map, getElem!_pos P _ hi]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (Fin.isLt _) (by decide))
    have hC := holds_ok (C := encode12.consts) (K := [(.v16, 20159#16), (.v17, 3329#16)]) (by lit_decide) e he f hf
    have h16 := hC _ (.head _)
    have h17 := hC _ (.tail _ (.head _))
    obtain ⟨a1, a2, a3⟩ := hj 0 (by decide)
    obtain ⟨b1, b2, b3⟩ := hj 1 (by decide)
    refine (canon_ok (by decide) h16 h17 ⟨a1, a2⟩).append fun g ⟨v, o⟩ => ?_
    have o1 := o .v1 (by decide) (by decide)
    refine (canon_ok (by decide) ((o _ (by decide) (by decide)).trans h16) ((o _ (by decide) (by decide)).trans h17)
      (by rw [o1]; exact ⟨b1, b2⟩)).mono fun g' ⟨v', o'⟩ j hj => ?_
    match j, hj with
    | 0, _ => exact (congrArg (BitVec.toNat · % 2 ^ 12) (o' .v0 (by decide) (by decide))).trans ((congrArg (· % 2 ^ 12) v).trans a3)
    | 1, _ => exact (congrArg (· % 2 ^ 12) (v'.trans (congrArg res o1))).trans b3

/-! ## Decoders -/

/-- `t` follows `s` when only `op1Clob` and the 512 bytes at `x1`, now `F` with 16 bits a coefficient,
have changed. -/
structure Decoded (s : State) (F : Poly) (t : State) : Prop where
  keep : Keep op1Clob s t
  frame : Frame [⟨s.gpr .x1, 512⟩] s.mem t.mem
  poly : PolyIsW 16 t.mem (s.gpr .x1) F

/-- What `post` of a decoder must compute of the fields `y` at bit `sh` of the lanes of `R`. -/
def PostOk (C : Consts) (n d sh : Nat) (R : List VReg) (G : Nat → Nat) (post : List VOp) : Prop :=
  ∀ e < 8, ∀ f, LConsts C e f → ∀ y : Nat → Nat, (∀ j, y j < 2 ^ d) → (∀ j < n, (f (R.getD j .v0)).toNat = 2 ^ sh * y j) →
    LW post f fun g => ∀ j < n, (g ([VReg.v0, .v1, .v2, .v3].getD j .v0)).toNat = G (y j)

theorem dec1_ok {V : List VReg} {n d sh nb : Nat} {C : Consts} {loads : List Access} {ops : List VOp} {R : List VReg} {pre post : List VOp}
    {G : Nat → Nat} (hw : Wf (decoder n nb C loads ops) .x1 (16 * n) V) (hops : ops = pre ++ post)
    (hp : Writes C V pre = true) (hl : LWrites V post = true) (hb : decBits C pre loads d sh R = true)
    (hR : R.length = n) (hn : (n = 2 ∨ n = 4) ∧ nb * 8 = d * (8 * n)) (hsd : sh + d ≤ 16) (hld : ∀ a ∈ loads, a.b = .x0)
    (hpost : PostOk C n d sh R G post) {s : State} {F : Poly}
    (hG : ∀ i < 256, G (fieldAt s.mem (s.gpr .x0) (32 * d) d i) = (F[i]!).val) (H : Op1 s (32 * d) 512) :
    WP isa (decoder n nb C loads ops).code s (Decoded s F) := by
  have hcn : (decoder n nb C loads ops).n * n = 32 := by rcases hn.1 with rfl | rfl <;> rfl
  have t1 : 16 * n * (decoder n nb C loads ops).n = 512 := by rw [Nat.mul_assoc, Nat.mul_comm n, hcn]
  have t0 : nb * (decoder n nb C loads ops).n = 32 * d := by
    have : 8 * (nb * (decoder n nb C loads ops).n) = 8 * (32 * d) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 8, hn.2, ← Nat.mul_assoc, Nat.mul_assoc _ n, Nat.mul_comm n, hcn]
      omega_using []
    exact Nat.eq_of_mul_eq_mul_left (by decide) this
  have ho := dec_ops (c := decoder n nb C loads ops) (n := n) (d := d) (sh := sh) (nb := nb) (V := V) (R := R)
    (G := G) (m := s.mem) (g := s.gpr) (fun p hp => (hw.consts p hp).1) hops hp hl hb hR (by rw [Nat.mul_comm, hn.2])
    hcn hsd rfl (fun a ha => ⟨hld a ha, by rw [hld a ha]; rfl⟩) hpost
  refine WP.mono (op1_ok hw rfl t0 t1 ⟨by omega_using [hsd], by decide⟩ H ho) fun t ⟨k, o⟩ => ⟨k, o.frame,
    polyIsW16_of_bytes fun j hj => ?_⟩
  rw [o.done j hj, bytesW16, bytesW16, hG _ (by omega_using [hj])]

/-- The value of `Decompress_d(y)`. -/
def decVal (d y : Nat) : Nat := Spec.MlKem.roundDiv (3329 * y) (2 ^ d) % 3329

theorem scale_run {d : Nat} (hd : decCheck d = true) : ∀ {vs : List VReg} {f : LEnv}, vs.Nodup → .v18 ∉ vs →
    f .v18 = 3329#16 → (∀ v ∈ vs, ∃ y < 2 ^ d, (f v).toNat = 2 ^ (15 - d) * y) →
    LW (scale vs) f fun g => (∀ v ∈ vs, ∀ y < 2 ^ d, (f v).toNat = 2 ^ (15 - d) * y → (g v).toNat = decVal d y) ∧
      ∀ r, r ∉ vs → g r = f r
  | [], f, _, _, _, _ => LW.of_eq rfl ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
  | v :: vs, f, hn, h18, hf, hy => by
    rw [List.nodup_cons] at hn
    simp only [List.mem_cons, not_or] at h18
    obtain ⟨y, y1, y2⟩ := hy v (List.mem_cons_self ..)
    obtain ⟨z, hz, ez⟩ := decCheck_ok hd y1 y2
    have step : laneRun (scale (v :: vs)) f = laneRun (scale vs) (f.set v z) := by
      simp only [scale, List.map_cons, laneRun, laneOp, VMulHOp.lane, hf, hz, Option.map_some, Option.bind_some]
    have hv : ∀ u ∈ vs, u ≠ v := fun u hu e => hn.1 (e ▸ hu)
    obtain ⟨g, hg, h1, h2⟩ := scale_run hd (f := f.set v z) hn.2 h18.2 ((LEnv.set_ne _ _ h18.1).trans hf) fun u hu => by
      rw [LEnv.set_ne _ _ (hv u hu)]; exact hy u (List.mem_cons_of_mem _ hu)
    refine ⟨g, step.trans hg, fun u hu y' hy' e' => ?_, fun r hr => ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hu
      · rw [h2 _ hn.1, LEnv.set_self, ez]
        have : y = y' := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (y2.symm.trans e')
        rw [this, decVal]
      · exact h1 u hu y' hy' (by rw [LEnv.set_ne _ _ (hv u hu)]; exact e')
    · simp only [List.mem_cons, not_or] at hr
      rw [h2 r hr.2, LEnv.set_ne _ _ hr.1]

theorem scale_post {C : Consts} {n d : Nat} (hn : n = 2 ∨ n = 4) (hd : decCheck d = true)
    (hC : holds C [(.v18, 3329#16)] = true) :
    PostOk C n d (15 - d) ([VReg.v0, .v1, .v2, .v3].take n) (decVal d) (scale ([VReg.v0, .v1, .v2, .v3].take n)) := by
  intro e he f hf y hy hv
  have mem : ∀ j < n, ([VReg.v0, .v1, .v2, .v3].take n).getD j .v0 ∈ [VReg.v0, .v1, .v2, .v3].take n ∧
      ([VReg.v0, .v1, .v2, .v3].take n).getD j .v0 = [VReg.v0, .v1, .v2, .v3].getD j .v0 := fun j hj => by
    rcases hn with rfl | rfl
    · match j, hj with
      | 0, _ | 1, _ => decide
    · match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ => decide
  have mem' : ∀ v ∈ [VReg.v0, .v1, .v2, .v3].take n, ∃ j < n, v = ([VReg.v0, .v1, .v2, .v3].take n).getD j .v0 := fun v hm => by
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hm
    refine ⟨j, Nat.lt_of_lt_of_le hj (by rw [List.length_take]; exact Nat.min_le_left _ _), ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, e]
  refine (scale_run hd (f := f) (by rcases hn with rfl | rfl <;> decide) (by rcases hn with rfl | rfl <;> decide)
    (holds_ok hC e he f hf _ (.head _)) fun v hm => ?_).mono fun g ⟨h, _⟩ j hj => ?_
  · obtain ⟨j, hj, rfl⟩ := mem' v hm
    exact ⟨y j, hy j, hv j hj⟩
  · have := h _ (mem j hj).1 (y j) (hy j) (hv j hj)
    rwa [(mem j hj).2] at this

theorem dec_val {d : Nat} (hd : d < 12) (m : Mem) (p : Addr) : ∀ i < 256,
    decVal d (fieldAt m p (32 * d) d i) = ((decodeDecompress d (Spec.Sha3.bytesAt m p (32 * d)))[i]!).val := fun i hi => by
  have h := byteDecode_getElem d (Spec.Sha3.bytesAt m p (32 * d)) hi
  rw [ite_eq_left hd, Nat.mod_mod, getElem!_pos (byteDecode _ _) _ hi] at h
  rw [getElem!_pos (decodeDecompress d (Spec.Sha3.bytesAt m p (32 * d))) _ hi, decodeDecompress, Vector.getElem_map, h]
  rfl

/-- `Decompress_d` of the fields of the `32 d` bytes at `x0`. -/
theorem decompress_ok {d : Nat} (hd : d = 1 ∨ d = 4 ∨ d = 5 ∨ d = 10 ∨ d = 11) {s : State} (H : Op1 s (32 * d) 512) :
    WP isa (decompress d).code s (Decoded s (decodeDecompress d (Spec.Sha3.bytesAt s.mem (s.gpr .x0) (32 * d)))) := by
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact dec1_ok (V := [.v0, .v1, .v2, .v3, .v4, .v5]) (n := 4) (d := 1) (sh := 14) (nb := 4) (R := [.v0, .v1, .v2, .v3]) (pre := fields4 ++ fields .v3 .v4 .v23)
      (post := scale [.v0, .v1, .v2, .v3]) (by lit_decide) rfl (by lit_decide) (by decide) (by lit_decide)
      rfl (by decide) (by decide) (by decide) (scale_post (.inr rfl) dec1 (by lit_decide)) (dec_val (by decide) _ _) H
  · exact dec1_ok (V := [.v0, .v1, .v2, .v3, .v4, .v5]) (n := 4) (d := 4) (sh := 11) (nb := 16) (R := [.v0, .v1, .v2, .v3]) (pre := fields4 ++ fields .v3 .v4 .v23)
      (post := scale [.v0, .v1, .v2, .v3]) (by lit_decide) rfl (by lit_decide) (by decide) (by lit_decide)
      rfl (by decide) (by decide) (by decide) (scale_post (.inr rfl) dec4 (by lit_decide)) (dec_val (by decide) _ _) H
  · exact dec1_ok (V := [.v0, .v1, .v2, .v3, .v4, .v5]) (n := 4) (d := 5) (sh := 10) (nb := 20) (R := [.v0, .v1, .v2, .v3]) (pre := fields4 ++ fields .v3 .v5 .v23)
      (post := scale [.v0, .v1, .v2, .v3]) (by lit_decide) rfl (by lit_decide) (by decide) (by lit_decide)
      rfl (by decide) (by decide) (by decide) (scale_post (.inr rfl) dec5 (by lit_decide)) (dec_val (by decide) _ _) H
  · exact dec1_ok (V := [.v0, .v1, .v2, .v3, .v4, .v5]) (n := 2) (d := 10) (sh := 5) (nb := 20) (R := [.v0, .v1]) (pre := fields .v0 .v4 .v20 ++ fields .v1 .v5 .v21)
      (post := scale [.v0, .v1]) (by lit_decide) rfl (by lit_decide) (by decide) (by lit_decide)
      rfl (by decide) (by decide) (by decide) (scale_post (.inl rfl) dec10 (by lit_decide)) (dec_val (by decide) _ _) H
  · exact dec1_ok (V := [.v0, .v1, .v2, .v3, .v4, .v5]) (n := 2) (d := 11) (sh := 4) (nb := 22) (R := [.v0, .v1])
      (pre := fields11 .v0 .v2 .v4 .v20 .v21 ++ fields11 .v1 .v2 .v5 .v22 .v23)
      (post := scale [.v0, .v1]) (by lit_decide) rfl (by lit_decide) (by decide) (by lit_decide)
      rfl (by decide) (by decide) (by decide) (scale_post (.inl rfl) dec11 (by lit_decide)) (dec_val (by decide) _ _) H

/-- `ByteDecode₁₂` of the 384 bytes at `x0`. -/
theorem decode12_ok {s : State} (H : Op1 s 384 512) :
    WP isa decode12.code s (Decoded s (Spec.MlKem.decode12 (Spec.Sha3.bytesAt s.mem (s.gpr .x0) 384))) := by
  refine dec1_ok (V := codecV) (n := 2) (d := 12) (sh := 0) (nb := 24) (R := [.v22, .v23]) (G := (· % 3329))
    (pre := split12 .v0 .v22 .v4 .v20 ++ split12 .v1 .v23 .v5 .v21) (post := reduce1 .v0 .v22 ++ reduce1 .v1 .v23)
    (by lit_decide) rfl (by lit_decide) (by decide) (by lit_decide) rfl (by decide) (by decide) (by decide)
    (fun e he f hf y hy hv => ?_) (fun i hi => ?_) H
  · have h17 : f .v17 = 3329#16 := holds_ok (K := [(.v17, 3329#16)]) (by lit_decide) e he f hf _ (.head _)
    have v0 : (f .v22).toNat = y 0 := by have := hv 0 (by decide); rwa [Nat.pow_zero, Nat.one_mul] at this
    have v1 : (f .v23).toNat = y 1 := by have := hv 1 (by decide); rwa [Nat.pow_zero, Nat.one_mul] at this
    refine (reduce1_ok (by decide) h17 (by rw [v0]; exact Nat.lt_trans (hy 0) (by decide))).append fun g ⟨a, o⟩ => ?_
    refine (reduce1_ok (by decide) ((o _ (by decide)).trans h17)
      (by rw [o _ (by decide), v1]; exact Nat.lt_trans (hy 1) (by decide))).mono fun g' ⟨a', o'⟩ j hj => ?_
    match j, hj with
    | 0, _ => exact (congrArg _ (o' _ (by decide))).trans (a.trans (by rw [v0]))
    | 1, _ => exact a'.trans (by rw [o _ (by decide), v1])
  · have h := byteDecode_getElem 12 (Spec.Sha3.bytesAt s.mem (s.gpr .x0) 384) hi
    rw [getElem!_pos (byteDecode _ _) _ hi] at h
    rw [getElem!_pos (Spec.MlKem.decode12 _) _ hi, Spec.MlKem.decode12, Vector.getElem_map, h]
    exact (Nat.mod_mod _ _).symm

end

/-!
# Calls of the codecs of polynomials stored with 16 bits

What a call of each function of `Impl.MlKem.AArch64.VecCodec` changes (`Kept`) and writes.
-/

section

open VG VG.AArch64 VG.Proof.MlKem VG.Proof.MlKem.AArch64 VG.Impl.MlKem.AArch64.VecCodec
open VG.Spec.MlKem (Poly compressEncode decodeDecompress)
open VG.Spec.Sha3 (bytesAt)

theorem not_link : ∀ r ∈ preserved, r ≠ .x30 → r ∉ linkRegs := by decide

/-- A call of code that writes only registers in `regs`, none of them preserved or `x30`. -/
theorem wp_call {name : String} {c : Prog isa} {s : State} {regs : List Reg} {rs : List Region} {Q : State → Prop}
    (hr : ∀ r ∈ .x30 :: preserved, r ∉ regs)
    (h : WP isa c s.callEntry fun t => Keep regs s.callEntry t ∧ Frame rs s.mem t.mem ∧ Q t) :
    WP isa (.call name c) s fun t => Kept rs s t ∧ Q t := by
  obtain ⟨t, u, e, k, f, q⟩ := h
  have ret : isa.ret s.callEntry u = some u := by
    simp only [isa, VG.AArch64.ret, k.get .x30 (hr _ (.head _)), ite_true]
  exact ⟨_, u, Exec.call (call_callEntry s) e ret, ⟨fun r hp h30 => by
    rw [k.get r (hr r (.tail _ hp))]
    exact State.callEntry_gpr s (not_link r hp h30), k.sp, k.rd, k.wr, f, k.vcs⟩, q⟩

/-- What a call that leaves `t` has written: `B` at `p`. -/
structure Wrote (N : Nat) (s : State) (p : Addr) (B : List Byte) (t : State) : Prop where
  kept : Kept [⟨p, N⟩] s t
  bytes : bytesAt t.mem p N = B

/-- What a call that leaves `t` has written: the polynomial `F` at `x1`. -/
structure WrotePoly (s : State) (F : Poly) (t : State) : Prop where
  kept : Kept [⟨s.gpr .x1, 512⟩] s t
  poly : PolyIsW 16 t.mem (s.gpr .x1) F

theorem entry_gpr (s : State) {r : Reg} (h : r ∉ linkRegs := by decide) : s.callEntry.gpr r = s.gpr r :=
  State.callEntry_gpr s h

theorem Enc2.entry {o : Int → Int → Int} {s : State} {P Q : Poly} {N : Nat} (h : Enc2 o s P Q N) :
    Enc2 o s.callEntry P Q N := by
  have e0 := entry_gpr s (r := .x0)
  have e1 := entry_gpr s (r := .x1)
  have e2 := entry_gpr s (r := .x2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e0]; exact h.p
  · rw [e1]; exact h.q
  · rw [e0, e1]; exact h.rng
  · rw [e0]; exact h.read0
  · rw [e1]; exact h.read1
  · rw [e2]; exact h.write
  · rw [e0, e2]; exact h.apart0
  · rw [e1, e2]; exact h.apart1

theorem Op1.entry {s : State} {M N : Nat} (h : Op1 s M N) : Op1 s.callEntry M N := by
  have e0 := entry_gpr s (r := .x0)
  have e1 := entry_gpr s (r := .x1)
  refine ⟨?_, ?_, ?_⟩
  · rw [e0]; exact h.read
  · rw [e1]; exact h.write
  · rw [e0, e1]; exact h.apart

theorem encoded_call {name : String} {c : Prog isa} {regs : List Reg} {s : State} {r : Reg} {N : Nat} {B : List Byte}
    (hr : ∀ r ∈ .x30 :: preserved, r ∉ regs) (h1 : r ∉ linkRegs) (hN : B.length = N)
    (h : WP isa c s.callEntry (Encoded regs s.callEntry (s.callEntry.gpr r) B)) :
    WP isa (.call name c) s (Wrote N s (s.gpr r) B) := by
  subst hN
  rw [entry_gpr s h1] at h
  exact WP.mono (wp_call hr (WP.mono h fun t ⟨k, f, b⟩ => ⟨k, f, b⟩)) fun t ⟨k, b⟩ => ⟨k, b⟩

theorem decoded_call {name : String} {c : Prog isa} {s : State} {F : Poly}
    (h : WP isa c s.callEntry (Decoded s.callEntry F)) : WP isa (.call name c) s (WrotePoly s F) := by
  have e1 := entry_gpr s (r := .x1)
  refine WP.mono (wp_call (regs := op1Clob) (rs := [⟨s.gpr .x1, 512⟩]) (Q := fun t => PolyIsW 16 t.mem (s.gpr .x1) F)
    (by decide) (WP.mono h fun t ⟨k, f, p⟩ => ⟨k, ?_, ?_⟩)) fun t ⟨k, p⟩ => ⟨k, p⟩
  · rw [← e1]; exact f
  · rw [← e1]; exact p

theorem addCompress_call {name : String} {d : Nat} (hd : d = 4 ∨ d = 5 ∨ d = 10 ∨ d = 11) {P Q : Poly} {s : State}
    (H : Enc2 (· + ·) s P Q (32 * d)) : WP isa (.call name (addCompress d).code) s
      (Wrote (32 * d) s (s.gpr .x2) (compressEncode d (Spec.MlKem.add P Q))) :=
  encoded_call (by decide) (by decide) (compressEncode_length _ _) (addCompress_ok hd H.entry)

theorem subCompress1_call {name : String} {P Q : Poly} {s : State} (H : Enc2 (· - ·) s P Q 32) :
    WP isa (.call name subCompress1.code) s (Wrote 32 s (s.gpr .x2) (compressEncode 1 (Spec.MlKem.sub P Q))) :=
  encoded_call (by decide) (by decide) (compressEncode_length 1 _) (subCompress1_ok H.entry)

theorem encode12_call {name : String} {P : Poly} {s : State} (hP : PolyIsS (-26632) 26632 s.mem (s.gpr .x0) P)
    (H : Op1 s 512 384) :
    WP isa (.call name encode12.code) s (Wrote 384 s (s.gpr .x1) (Spec.MlKem.encode12 P)) :=
  encoded_call (by decide) (by decide) (encode12_length _)
    (encode12_ok (by rw [entry_gpr s (r := .x0)]; exact hP) H.entry)

theorem decompress_call {name : String} {d : Nat} (hd : d = 1 ∨ d = 4 ∨ d = 5 ∨ d = 10 ∨ d = 11) {s : State}
    (H : Op1 s (32 * d) 512) : WP isa (.call name (decompress d).code) s
      (WrotePoly s (decodeDecompress d (bytesAt s.mem (s.gpr .x0) (32 * d)))) := by
  have h := decompress_ok hd H.entry
  rw [entry_gpr s (r := .x0)] at h
  exact decoded_call h

theorem decode12_call {name : String} {s : State} (H : Op1 s 384 512) : WP isa (.call name decode12.code) s
    (WrotePoly s (Spec.MlKem.decode12 (bytesAt s.mem (s.gpr .x0) 384))) := by
  have h := decode12_ok H.entry
  rw [entry_gpr s (r := .x0)] at h
  exact decoded_call h

end

end VG.Proof.MlKem.AArch64.VecCodec
