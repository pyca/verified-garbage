module

public import VerifiedGarbage.Proof.Sha3.Arm.Round
public import VerifiedGarbage.Impl.SlhDsa.Arm.Thash4
import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Lit
import VerifiedGarbage.Proof.Framework.Bitslice.Lanes
import VerifiedGarbage.Proof.Framework.Arm.Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MdStream.Arm.Common
import VerifiedGarbage.Proof.Sha512.Arm.Rounds
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Block
meta import VerifiedGarbage.Proof.Sha3.Arm.Round
meta import VerifiedGarbage.Impl.SlhDsa.Arm.Thash4
meta import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Lit
meta import VerifiedGarbage.Proof.Framework.Bitslice.Lanes
meta import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

-- separate module: its checks by evaluation cost more than its imports, and build in parallel with `Thash4Lane`

/-!
# SLH-DSA on ARMv7: SHAKE's `thash4`, the absorption of a short message

`absorbS n` (`Impl/SlhDsa/Arm/Thash4.lean`) stores at `work + 200` the
padded state of a message of `8 m` bytes, `lo n ≤ m ≤ 16`, interleaved and
rotated as `vg_keccak_f1600_rounds_out{k}` takes it (`absorbS_ok`):

* `zeroPre n`, checked by evaluation over the lane domain, as `enter` is
  (`Proof/Sha3/Arm/Round.lean`): the masks, and lanes `lo n` to 24 zero
  (`zeroPre_ok`);
* the loop: each `step` stores the next lane of the message, interleaved
  but not rotated (`laneRaw`, checked by evaluation: `laneRaw_ok`), with
  the lanes before it (`SInv`, `step_ok`, `msgLoop_ok`);
* `absorbPost n`: SHAKE's suffix in lane `m`, and lanes 1 to `lo n`
  rotated as stored (`rotLane_ok`, one shape for every lane); `tailRot`:
  the lanes up to `m` rotated, by induction (`tailRotN_ok`); `topBit`: the
  last bit of the padding.

The state's words are those of the lanes `P m j` (`Img`): the message's
lanes, `0x1f` in lane `m`, zero after it; rotated, as stored, up to a lane
(`Rot`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Thash4

open VG VG.Arm VG.Arm.Straight VG.Bitslice
open VG.Proof.Sha3.Arm (stw stw_xor inBit envL laneRel_const laneRel_ofNat bitOf_lane getLsbD_half Lane)
open VG.Proof.MdStream.Arm (Upd Mupd Fupd op2_imm op2_reg wp_mov wp_add wp_sub wp_subs wp_cmp wp_ldr wp_str)
open VG.Proof.Sha512.Arm (wp_eor)
open VG.Impl.Sha3.Arm (half rot sub32)
open VG.Impl.SlhDsa.Arm.Thash4 (lo zeroPre laneRaw step rotWord rotLane absorbPost tailRotN tailRot topBit absorbS
  absorbPre)

/-! ## The masks, and the lanes zeroed -/

/-- The masks of the exchanges, in their registers. -/
def MasksT (s : State) : Prop :=
  s.gpr .r0 = 0x0000ffff#32 ∧ s.gpr .r1 = 0x00ff00ff#32 ∧ s.gpr .r9 = 0x0f0f0f0f#32 ∧
    s.gpr .r10 = 0x33333333#32 ∧ s.gpr .r11 = 0x55555555#32

/-- The state at `work + 200` (slots 50 to 99 of `r4`). -/
def cfgZ : Cfg := { base := .r4, slots := 100, ext := .r5, exts := 0 }

def postZ (n : Nat) (e : Env (Nat × Nat)) : Bool :=
  ((List.range (50 - 2 * lo n)).all fun i => e.slot (50 + 2 * lo n + i) == some (0, 0)) &&
    e.cst .r0 == some 0x0000ffff && e.cst .r1 == some 0x00ff00ff && e.cst .r9 == some 0x0f0f0f0f &&
    e.cst .r10 == some 0x33333333 && e.cst .r11 == some 0x55555555

/-- The registers that the absorption keeps. -/
def keptZ (is : List Instr) : Bool :=
  [Reg.r2, .r3, .r4, .r5, .r6, .r7, .r8, .lr].all fun r => is.all fun i => !clobbers i r

private theorem zeroPre16_check :
    (check (lanes 32 0) cfgZ (fun _ => none) (instrs Thash4Lit.zeroPre16.lit) envL (postZ 16) &&
      keptZ (instrs Thash4Lit.zeroPre16.lit)) = true := by lit_decide
private theorem zeroPre24_check :
    (check (lanes 32 0) cfgZ (fun _ => none) (instrs Thash4Lit.zeroPre24.lit) envL (postZ 24) &&
      keptZ (instrs Thash4Lit.zeroPre24.lit)) = true := by lit_decide
private theorem zeroPre32_check :
    (check (lanes 32 0) cfgZ (fun _ => none) (instrs Thash4Lit.zeroPre32.lit) envL (postZ 32) &&
      keptZ (instrs Thash4Lit.zeroPre32.lit)) = true := by lit_decide

private theorem zeroPre_check {n : Nat} (hn : n = 16 ∨ n = 24 ∨ n = 32) :
    (check (lanes 32 0) cfgZ (fun _ => none) (zeroPre n) envL (postZ n) && keptZ (zeroPre n)) = true := by
  rcases hn with rfl | rfl | rfl
  · have h := zeroPre16_check; rw [← Thash4Lit.zeroPre16.lit_eq] at h; exact h
  · have h := zeroPre24_check; rw [← Thash4Lit.zeroPre24.lit_eq] at h; exact h
  · have h := zeroPre32_check; rw [← Thash4Lit.zeroPre32.lit_eq] at h; exact h

theorem zeroPre_ok {n : Nat} (hn : n = 16 ∨ n = 24 ∨ n = 32) {s : State} (hok : Ok cfgZ s) :
    ∃ s', runBlock isa (zeroPre n) s = some s' ∧
      (∀ i < 50 - 2 * lo n, s'.mem.readW (wordAddr (s.gpr .r4) (50 + (2 * lo n + i))) 32 = 0) ∧
      MasksT s' ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      (∀ r ∈ [Reg.r2, .r3, .r4, .r5, .r6, .r7, .r8, .lr], s'.gpr r = s.gpr r) ∧
      Frame [⟨State.addr (s.gpr .r4), 400⟩] s.mem s'.mem := by
  have hc := zeroPre_check hn
  simp only [Bool.and_eq_true] at hc
  obtain ⟨e', he, hpost⟩ := of_check _ _ _ hc.1
  have hrel : Rel (LaneRel 0 0) cfgZ (fun _ => none) envL s :=
    ⟨(fun _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h),
      (fun _ _ h => by cases h)⟩
  obtain ⟨s', hs', p⟩ := run lanes_sound hok hrel he
  simp only [postZ, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hpost
  obtain ⟨⟨⟨⟨⟨hz, h0⟩, h1⟩, h9⟩, h10⟩, h11⟩ := hpost
  refine ⟨s', hs', fun i hi => ?_, ⟨p.rel.cst _ _ h0, p.rel.cst _ _ h1, p.rel.cst _ _ h9, p.rel.cst _ _ h10,
    p.rel.cst _ _ h11⟩, p.rd, p.wr, p.sp,
    fun r hr => p.other r (by rw [List.all_eq_true.mp hc.2 r hr]; exact Bool.noConfusion), p.frame⟩
  have hs : LaneRel 0 0 (0, 0) (s'.mem.readW (wordAddr (s.gpr .r4) (50 + (2 * lo n + i))) 32) := by
    have := p.rel.slot (50 + 2 * lo n + i) _ (show 50 + 2 * lo n + i < 100 by omega_using [hi]) (hz i hi)
    rw [p.base, Nat.add_assoc] at this
    exact this
  rw [laneRel_const hs]
  rfl

/-! ## A lane of the message, interleaved -/

/-- The lane's two words at `lr` (slots), the message's lane at `r5`
(external words). -/
def cfgL : Cfg := { base := .lr, slots := 2, ext := .r5, exts := 2 }

/-- The masks as the evaluator knows them. -/
def envT : Env (Nat × Nat) where
  reg r := match r with
    | .r0 => some (0x0000ffff, 0) | .r1 => some (0x00ff00ff, 0) | .r9 => some (0x0f0f0f0f, 0)
    | .r10 => some (0x33333333, 0) | .r11 => some (0x55555555, 0) | _ => none
  slot _ := none

theorem rel_masksT {s : State} (hm : MasksT s) (r : Reg) (v : Nat × Nat) (h : envT.reg r = some v) (k A : Nat) :
    LaneRel k A v (s.gpr r) := by
  obtain ⟨h0, h1, h9, h10, h11⟩ := hm
  cases r <;> simp only [envT, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · rw [h0]; exact laneRel_ofNat (by decide)
  · rw [h1]; exact laneRel_ofNat (by decide)
  · rw [h9]; exact laneRel_ofNat (by decide)
  · rw [h10]; exact laneRel_ofNat (by decide)
  · rw [h11]; exact laneRel_ofNat (by decide)

def postL (e : Env (Nat × Nat)) : Bool := e.slot 0 == some (outWord (inBit 0)) && e.slot 1 == some (outWord (inBit 1))

/-- The registers that `laneRaw` keeps: all but `r2`, `r3` and `r12`. -/
def keptL (is : List Instr) : Bool :=
  [Reg.r0, .r1, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .lr].all fun r => is.all fun i => !clobbers i r

private theorem laneRaw_check' :
    (check (lanes 32 11) cfgL (linExt 0) (instrs Thash4Lit.laneRawCode.lit) envT postL &&
      keptL (instrs Thash4Lit.laneRawCode.lit)) = true := by lit_decide

private theorem laneRaw_check :
    (check (lanes 32 11) cfgL (linExt 0) laneRaw envT postL && keptL laneRaw) = true := by
  have h := laneRaw_check'; rw [← Thash4Lit.laneRawCode.lit_eq] at h; exact h

theorem stw_lane0 (v : Lane) (h : Nat) : stw v 0 h = Impl.Sha3.Arm.half h v := by
  apply BitVec.eq_of_getLsbD_eq; intro q hq
  rw [stw, getLsbD_rotateRight_lt _ _ _ hq]
  simp [Impl.Sha3.Arm.rot, Impl.Sha3.Arm.sub32, Nat.mod_eq_of_lt hq]

/-- The lane at `r5`, interleaved but not rotated, at `lr`. -/
theorem laneRaw_ok {s : State} (hok : Ok cfgL s) (hm : MasksT s) :
    ∃ s', runBlock isa laneRaw s = some s' ∧
      (∀ h < 2, s'.mem.readW (wordAddr (s.gpr .lr) h) 32 = Impl.Sha3.Arm.half h
        (s.mem.readW (wordAddr (s.gpr .r5) 1) 32 ++ s.mem.readW (wordAddr (s.gpr .r5) 0) 32)) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      (∀ r ∈ [Reg.r0, .r1, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .lr], s'.gpr r = s.gpr r) ∧
      Frame [⟨State.addr (s.gpr .lr), 8⟩] s.mem s'.mem := by
  let W : Nat → BitVec 32 := fun i => s.mem.readW (wordAddr (s.gpr .r5) i) 32
  have hc := laneRaw_check
  simp only [Bool.and_eq_true] at hc
  obtain ⟨e', he, hpost⟩ := of_check _ _ _ hc.1
  have hrel : Rel (LaneRel 11 (assign W (2 ^ 11))) cfgL (linExt 0) envT s := by
    refine ⟨(fun r v h => rel_masksT hm r v h _ _), (fun _ _ _ h => by cases h), (fun j a hj h => ?_),
      (fun _ _ h => by cases h)⟩
    simp only [linExt, Option.some.injEq, Nat.zero_add] at h
    subst h
    exact inWord_rel W (by have : j < 2 := hj; omega_using [this])
  obtain ⟨s', hs', p⟩ := run lanes_sound hok hrel he
  simp only [postL, Bool.and_eq_true, beq_iff_eq] at hpost
  refine ⟨s', hs', fun h hh => ?_, p.rd, p.wr, p.sp,
    fun r hr => p.other r (by rw [List.all_eq_true.mp hc.2 r hr]; exact Bool.noConfusion), p.frame⟩
  have hs : LaneRel 11 (assign W (2 ^ 11)) (outWord (inBit h)) (s'.mem.readW (wordAddr (s.gpr .lr) h) 32) := by
    have := p.rel.slot h (outWord (inBit h)) (show h < 2 by omega_using [hh])
      (by rcases (show h = 0 ∨ h = 1 by omega_using [hh]) with rfl | rfl; exacts [hpost.1, hpost.2])
    rw [p.base] at this
    exact this
  have bits := outWord_rel (fun q _ a ha => by
    simp only [inBit, List.mem_singleton] at ha; subst ha; omega_using [hh]) hs
  rw [← stw_lane0]
  apply BitVec.eq_of_getLsbD_eq; intro q hq
  have hq' : (q + Impl.Sha3.Arm.sub32 0 (Impl.Sha3.Arm.rot 0 h)) % 32 < 32 := Nat.mod_lt _ (by decide)
  rw [bits q hq, stw, getLsbD_rotateRight_lt _ _ _ hq, getLsbD_half]
  simp only [inBit, xorBits_cons, xorBits_nil, Bool.xor_false, hq', decide_true, Bool.true_and,
    show h / 2 = 0 by omega_using [hh], show h % 2 = h by omega_using [hh]]
  have := bitOf_lane W 0 (b := 2 * ((q + Impl.Sha3.Arm.sub32 0 (Impl.Sha3.Arm.rot 0 h)) % 32) + h)
    (by omega_using [hq', hh])
  simpa using this

/-! ## The state's words -/

/-- Word `q` of the state at `b + 200`. -/
abbrev sw (b : BitVec 32) (q : Nat) : Addr := wordAddr b (50 + q)

/-- `F` with word `q₀` replaced by `v`. -/
def upd (F : Nat → BitVec 32) (q₀ : Nat) (v : BitVec 32) : Nat → BitVec 32 := fun q => if q = q₀ then v else F q

theorem sw_write {b : BitVec 32} (hb : b.toNat + 400 ≤ 2 ^ 32) {m : Mem} {q₀ q : Nat} (h₀ : q₀ < 50) (hq : q < 50)
    (v : BitVec 32) : (m.writeW (sw b q₀) v).readW (sw b q) 32 = upd (fun q => m.readW (sw b q) 32) q₀ v q := by
  simp only [upd]
  by_cases e : q = q₀
  · subst e; rw [ite_eq_left rfl]; exact Mem.readW_writeW_self32 _ _ _
  · rw [ite_eq_right e]
    exact Mem.readW_writeW_sep (slot_sep b (by omega_using [hb, hq]) (by omega_using [hb, h₀])
      (by omega_using [e])) (by decide)

theorem sw_frame {b : BitVec 32} (hb : b.toNat + 400 ≤ 2 ^ 32) (m : Mem) {q₀ : Nat} (h₀ : q₀ < 50) (v : BitVec 32) :
    Frame [⟨State.addr b, 400⟩] m (m.writeW (sw b q₀) v) :=
  (Frame.refl _ _).writeW (List.mem_singleton_self _) v
    (slot_contains b (n := 100) (k := 50 + q₀) (by omega_using [h₀]) (by omega_using [hb]))

/-- Where the absorption reads and writes: `work` (`lb` bytes at `b`), and the
message (`8 m` bytes at `E + oe`, within `le` bytes at `E`). -/
structure Area (b E : BitVec 32) (lb le oe m : Nat) (s : State) : Prop where
  hB : (⟨State.addr b, lb⟩ : Region) ∈ s.wr
  hE : (⟨State.addr E, le⟩ : Region) ∈ s.rd ++ s.wr
  fB : b.toNat + lb ≤ 2 ^ 32
  fE : E.toNat + le ≤ 2 ^ 32
  hlb : 400 ≤ lb
  hle : oe + 8 * m ≤ le
  d : Region.Disjoint ⟨State.addr b, lb⟩ ⟨State.addr E, le⟩

section
variable {b E : BitVec 32} {lb le oe m : Nat} {s : State}

theorem Area.congr (A : Area b E lb le oe m s) {t : State} (hrd : t.rd = s.rd) (hwr : t.wr = s.wr) :
    Area b E lb le oe m t :=
  { A with hB := by rw [hwr]; exact A.hB, hE := by rw [hrd, hwr]; exact A.hE }

theorem Area.fit (A : Area b E lb le oe m s) : b.toNat + 400 ≤ 2 ^ 32 := by
  have h₁ := A.fB; have h₂ := A.hlb; omega_using [h₁, h₂]

/-- A word of the state is writable. -/
theorem Area.sw_in (A : Area b E lb le oe m s) {q : Nat} (hq : q < 50) : InRegions s.wr (sw b q) 4 :=
  in_off A.hB A.fB (by have := A.hlb; omega_using [this, hq]) (by decide)

/-- The message is not in the state. -/
theorem Area.msg (A : Area b E lb le oe m s) {m₀ m₁ : Mem} (hf : Frame [⟨State.addr b, 400⟩] m₀ m₁) {k : Nat}
    (hk : k < 2 * m) :
    m₁.readW (wordAddr (E + BitVec.ofNat 32 oe) k) 32 = m₀.readW (wordAddr (E + BitVec.ofNat 32 oe) k) 32 := by
  have hl := A.hle
  refine hf.readW (r := ⟨State.addr E, le⟩) ?_ (fun r hr => ?_) (by decide)
  · rw [wordAddr, Offset.add_add]
    exact contains_off A.fE (by omega_using [hl, hk]) (by decide)
  · rw [List.mem_singleton] at hr; subst hr
    exact A.d.symm.sub_right (Region.sub_prefix A.hlb)

end

/-- The message's lane `j`, at `e`. -/
abbrev ML (M : Mem) (e : BitVec 32) (j : Nat) : Lane :=
  M.readW (wordAddr e (2 * j + 1)) 32 ++ M.readW (wordAddr e (2 * j)) 32

theorem half_zero (h : Nat) : half h (0 : Lane) = 0 := by
  have e : ∀ k, Impl.Sha3.Arm.evenBits 0 k = 0 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => simp [Impl.Sha3.Arm.evenBits, ih]
  simp [half, e]

theorem stw_zero (j h : Nat) : stw 0 j h = 0 := by
  rw [stw, half_zero]
  apply BitVec.eq_of_getLsbD_eq; intro q hq
  rw [getLsbD_rotateRight_lt _ _ _ hq]
  simp

/-! ## The loop over the message's lanes -/

/-- After `i` lanes of the message, from `s₀`: the message's lanes so far
interleaved, the lanes from `lo n` zero. -/
structure SInv (n m : Nat) (b E : BitVec 32) (oe : Nat) (s₀ : State) (i : Nat) (t : State) : Prop where
  rd : t.rd = s₀.rd
  wr : t.wr = s₀.wr
  sp : t.sp = s₀.sp
  r4 : t.gpr .r4 = b
  r5 : t.gpr .r5 = E + BitVec.ofNat 32 (oe + 8 * i)
  r6 : t.gpr .r6 = s₀.gpr .r6
  r7 : t.gpr .r7 = BitVec.ofNat 32 (8 * (m - i))
  r8 : t.gpr .r8 = s₀.gpr .r8
  lr : t.gpr .lr = b + BitVec.ofNat 32 (200 + 8 * i)
  masks : MasksT t
  low : ∀ q < 2 * i, t.mem.readW (sw b q) 32 = half (q % 2) (ML s₀.mem (E + BitVec.ofNat 32 oe) (q / 2))
  high : ∀ q < 50, 2 * lo n ≤ q → 2 * i ≤ q → t.mem.readW (sw b q) 32 = 0
  frame : Frame [⟨State.addr b, 400⟩] s₀.mem t.mem

theorem step_ok {n m : Nat} (hm16 : m ≤ 16) {b E : BitVec 32} {lb le oe : Nat} {s₀ : State}
    (A : Area b E lb le oe m s₀) {i : Nat} (hi : i < m) {t : State} (hI : SInv n m b E oe s₀ i t) :
    WP isa (.block step) t fun t' => SInv n m b E oe s₀ (i + 1) t' ∧ t'.z = decide (i + 1 = m) := by
  have hfit := A.fit
  have hl := A.hle
  have hlb := A.hlb
  have At : Area b E lb le oe m t := A.congr hI.rd hI.wr
  have hok : Ok cfgL t :=
    Proof.Sha3.Arm.ok_offs (c := cfgL) (lb := lb) (le := le) (ob := 200 + 8 * i) (oe := oe + 8 * i) hI.lr hI.r5
      At.hB At.hE A.fB A.fE (by show 200 + 8 * i + 4 * 2 ≤ lb; omega_using [hi, hm16, hlb])
      (by show oe + 8 * i + 4 * 2 ≤ le; omega_using [hi, hl]) A.d
  obtain ⟨s₁, hs₁, hw₁, rd₁, wr₁, sp₁, g₁, f₁⟩ := laneRaw_ok hok hI.masks
  refine WP.block_append (WP.of_runBlock ⟨s₁, hs₁, ?_⟩)
  refine wp_add (op2_imm (by decide)) fun s₂ u₂ => wp_add (op2_imm (by decide)) fun s₃ u₃ =>
    wp_subs (op2_imm (by decide)) fun s₄ u₄ hz => WP.block_nil ?_
  have g : ∀ r ∈ [Reg.r0, .r1, .r4, .r6, .r8, .r9, .r10, .r11], s₄.gpr r = t.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have h₅ : r ≠ .r5 ∧ r ≠ .lr ∧ r ≠ .r7 ∧ r ∈ [Reg.r0, .r1, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .lr] := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [u₄.other r h₅.2.2.1, u₃.other r h₅.2.1, u₂.other r h₅.1, g₁ r h₅.2.2.2]
  have hm : s₄.mem = s₁.mem := by rw [u₄.mem, u₃.mem, u₂.mem]
  -- the lane's words, at `sw b (2 i + h)`
  have elr : ∀ h < 2, wordAddr (t.gpr .lr) h = sw b (2 * i + h) := fun h hh => by
    rw [hI.lr, wordAddr, Offset.add_add, show 200 + 8 * i + 4 * h = 4 * (50 + (2 * i + h)) by omega_using []]
  have ew : ∀ h < 2, wordAddr (t.gpr .r5) h = wordAddr (E + BitVec.ofNat 32 oe) (2 * i + h) := fun h hh => by
    rw [hI.r5, wordAddr, wordAddr, Offset.add_add, Offset.add_add,
      show oe + 8 * i + 4 * h = oe + 4 * (2 * i + h) by omega_using []]
  have hmsg : ∀ k < 2, t.mem.readW (wordAddr (t.gpr .r5) k) 32 =
      s₀.mem.readW (wordAddr (E + BitVec.ofNat 32 oe) (2 * i + k)) 32 := fun k hk => by
    rw [ew k hk]; exact A.msg hI.frame (by omega_using [hi, hk])
  -- the other words are kept
  have ea : ∀ q < 50, sw b q = State.addr b + BitVec.ofNat 64 (200 + 4 * q) := fun q hq => by
    rw [sw, wordAddr, addr_add (by omega_using [hfit, hq]), show 4 * (50 + q) = 200 + 4 * q by omega_using []]
  have elr' : State.addr (t.gpr .lr) = State.addr b + BitVec.ofNat 64 (200 + 8 * i) := by
    rw [hI.lr, addr_add (by omega_using [hfit, hi, hm16])]
  have keep : ∀ q < 50, q ≠ 2 * i → q ≠ 2 * i + 1 → s₁.mem.readW (sw b q) 32 = t.mem.readW (sw b q) 32 :=
    fun q hq h₁ h₂ => f₁.readW (Region.contains_self _ _) (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      rw [ea q hq, elr']
      exact Offset.disjoint _ (by omega_using [h₁, h₂]) (by omega_using [hq]) (by omega_using [hi, hm16]))
      (by decide)
  have hnew : ∀ h < 2, s₁.mem.readW (sw b (2 * i + h)) 32 = half h (ML s₀.mem (E + BitVec.ofNat 32 oe) i) := by
    intro h hh
    have h0 := hmsg 0 (by decide)
    rw [Nat.add_zero] at h0
    rw [← elr h hh, hw₁ h hh, hmsg 1 (by decide), h0]
  refine ⟨⟨by rw [u₄.rd, u₃.rd, u₂.rd, rd₁, hI.rd], by rw [u₄.wr, u₃.wr, u₂.wr, wr₁, hI.wr],
    by rw [u₄.sp, u₃.sp, u₂.sp, sp₁, hI.sp], by rw [g _ (by simp), hI.r4], ?_, by rw [g _ (by simp), hI.r6], ?_,
    by rw [g _ (by simp), hI.r8], ?_,
    ⟨by rw [g _ (by simp)]; exact hI.masks.1, by rw [g _ (by simp)]; exact hI.masks.2.1,
      by rw [g _ (by simp)]; exact hI.masks.2.2.1, by rw [g _ (by simp)]; exact hI.masks.2.2.2.1,
      by rw [g _ (by simp)]; exact hI.masks.2.2.2.2⟩, fun q hq => ?_, fun q hq h₁ h₂ => ?_, ?_⟩, ?_⟩
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, g₁ _ (by simp), hI.r5,
      show (8 : BitVec 32) = BitVec.ofNat 32 8 from rfl, Offset.add_add, show oe + 8 * i + 8 = oe + 8 * (i + 1) by omega_using []]
  · rw [u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), g₁ _ (by simp), hI.r7,
      show (8 : BitVec 32) = BitVec.ofNat 32 8 from rfl, VG.Proof.MdStream.Arm.sub_ofNat (by omega_using [hi]),
      show 8 * (m - i) - 8 = 8 * (m - (i + 1)) by omega_using [hi]]
  · rw [u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), g₁ _ (by simp), hI.lr,
      show (8 : BitVec 32) = BitVec.ofNat 32 8 from rfl, Offset.add_add, show 200 + 8 * i + 8 = 200 + 8 * (i + 1) by omega_using []]
  · rw [hm]
    by_cases c : q < 2 * i
    · rw [keep q (by omega_using [c, hi, hm16]) (by omega_using [c]) (by omega_using [c])]; exact hI.low q c
    · have hh : q - 2 * i < 2 := by omega_using [hq, c]
      rw [show q = 2 * i + (q - 2 * i) by omega_using [c], hnew _ hh,
        show (2 * i + (q - 2 * i)) % 2 = q - 2 * i by omega_using [hh], show (2 * i + (q - 2 * i)) / 2 = i by omega_using [hh]]
  · rw [hm, keep q hq (by omega_using [h₂]) (by omega_using [h₂])]
    exact hI.high q hq h₁ (by omega_using [h₂])
  · rw [hm]
    refine hI.frame.trans (f₁.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩)
    rw [List.mem_singleton] at hr; subst hr
    rw [elr']
    exact Offset.sub_base _ (by omega_using [hi, hm16])
  · rw [hz, u₃.other _ (by decide), u₂.other _ (by decide), g₁ _ (by simp), hI.r7,
      show (8 : BitVec 32) = BitVec.ofNat 32 8 from rfl, VG.Proof.MdStream.Arm.sub_beq (by omega_using [hm16]) (by decide)]
    exact decide_eq_decide.mpr (by omega_using [hi])

theorem msgLoop_ok {n m : Nat} (hm0 : 1 ≤ m) (hm16 : m ≤ 16) {b E : BitVec 32} {lb le oe : Nat} {s₀ : State}
    (A : Area b E lb le oe m s₀) {t : State} (hI : SInv n m b E oe s₀ 0 t) :
    WP isa (.loop (.block step) .ne) t (SInv n m b E oe s₀ m) := by
  refine WP.loop (M := isa) (Q := SInv n m b E oe s₀ m)
    (fun (k : Nat) (u : State) => ∃ i, k = m - i ∧ i + 1 ≤ m ∧ SInv n m b E oe s₀ i u) ?_ m t
    ⟨0, rfl, hm0, hI⟩
  rintro k u ⟨i, rfl, hi, hIi⟩
  refine WP.mono (step_ok hm16 A hi hIi) fun u' ⟨h1, hz⟩ => ?_
  have ev : isa.eval .ne u' = some (!u'.z) := rfl
  by_cases e : i + 1 = m
  · exact Or.inl ⟨by rw [ev, hz, decide_eq_true e]; rfl, e ▸ h1⟩
  · exact Or.inr ⟨by rw [ev, hz, decide_eq_false e]; rfl, _, by omega_using [hi, e], i + 1, rfl,
      by omega_using [hi, e], h1⟩

/-! ## The padding, and the rotations -/

section
variable (M : Mem) (e : BitVec 32) (m : Nat)

/-- Lane `j` of the padded state but for its last bit: the message's lanes,
SHAKE's suffix `0x1f` in lane `m`, zero after it. -/
def P (j : Nat) : Lane := if j < m then ML M e j else if j = m then 0x1f else 0

/-- Its words, as stored for the lanes up to `t`, not rotated after. -/
def Rot (t q : Nat) : BitVec 32 :=
  if q / 2 ≤ t then stw (P M e m (q / 2)) (q / 2) (q % 2) else half (q % 2) (P M e m (q / 2))

/-- SHAKE's padding in lane `j ≥ m` of a message of `8 m` bytes: `0x1f` in
byte `8 m`, `0x80` in byte 135. -/
def padLane (j : Nat) : Lane := (if j = m then 0x1f else 0) ^^^ (if j = 16 then 0x8000000000000000 else 0)

end

/-- From `s₀`, after the loop: `r4`–`r8` as they were, memory changed only in
the state, whose words are `F`. -/
structure PInv (b : BitVec 32) (s₀ : State) (F : Nat → BitVec 32) (t : State) : Prop where
  rd : t.rd = s₀.rd
  wr : t.wr = s₀.wr
  sp : t.sp = s₀.sp
  regs : ∀ r ∈ [Reg.r4, .r5, .r6, .r7, .r8], t.gpr r = s₀.gpr r
  frame : Frame [⟨State.addr b, 400⟩] s₀.mem t.mem
  img : ∀ q < 50, t.mem.readW (sw b q) 32 = F q

theorem PInv.congr {b : BitVec 32} {s₀ t : State} {F G : Nat → BitVec 32} (h : PInv b s₀ F t)
    (hF : ∀ q < 50, F q = G q) : PInv b s₀ G t :=
  { h with img := fun q hq => (h.img q hq).trans (hF q hq) }

theorem op2_rorT {s : State} {r : Reg} {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 31) :
    (Impl.Sha3.Arm.ror r n).eval s = some ((s.gpr r).rotateRight n) := by
  simp [Impl.Sha3.Arm.ror, Op2.eval, show n ≠ 0 by omega_using [h1], h1, h2]

section
variable {b E : BitVec 32} {lb le oe m : Nat} {s₀ : State} (A : Area b E lb le oe m s₀) (h4 : s₀.gpr .r4 = b)
include A h4

/-- A word of the state rotated as stored. -/
theorem rotWord_ok {j h : Nat} (hq : 2 * j + h < 50) {F : Nat → BitVec 32} {t : State} (hI : PInv b s₀ F t) :
    WP isa (.block (rotWord j h)) t
      (PInv b s₀ (upd F (2 * j + h) ((F (2 * j + h)).rotateRight (sub32 0 (rot j h))))) := by
  have hfit := A.fit
  unfold rotWord
  split
  · rename_i h0
    refine WP.block_nil (hI.congr fun q _ => ?_)
    simp only [upd]
    split
    · rename_i e; subst e; rw [h0]; exact (Proof.Sha3.Arm.ror_of_mod (by decide) _).symm
    · rfl
  · rename_i h0
    have hr := Proof.Sha3.Arm.rot_lt j h
    have t4 : t.gpr .r4 = b := by rw [hI.regs _ (by simp), h4]
    have ea : State.addr (t.gpr .r4 + BitVec.ofNat 32 (Impl.SlhDsa.Arm.Thash4.oPs + Impl.Sha3.Arm.wOff j h)) =
        sw b (2 * j + h) := by
      rw [t4, sw, wordAddr]
      simp only [Impl.SlhDsa.Arm.Thash4.oPs, Impl.Sha3.Arm.wOff]
      rw [show 200 + (8 * j + 4 * h) = 4 * (50 + (2 * j + h)) by omega_using []]
    have hin : InRegions t.wr (sw b (2 * j + h)) 4 := (A.congr hI.rd hI.wr).sw_in hq
    have ho : Impl.SlhDsa.Arm.Thash4.oPs + Impl.Sha3.Arm.wOff j h < 4096 := by
      simp only [Impl.SlhDsa.Arm.Thash4.oPs, Impl.Sha3.Arm.wOff]; omega_using [hq]
    refine wp_ldr ho ea ⟨_, (hin.choose_spec.1 |> List.mem_append_right _), hin.choose_spec.2⟩ fun t₁ u₁ => ?_
    refine wp_mov (op2_rorT (by omega_using [hr, h0]) (by omega_using [hr, h0])) fun t₂ u₂ => ?_
    refine wp_str (a := sw b (2 * j + h)) ho (by rw [u₂.other _ (by decide), u₁.other _ (by decide)]; exact ea)
      (by rw [u₂.wr, u₁.wr]; exact hin) fun t₃ m₃ => WP.block_nil ?_
    have hm : t₃.mem = t.mem.writeW (sw b (2 * j + h)) ((F (2 * j + h)).rotateRight (32 - rot j h)) := by
      rw [m₃.mem, u₂.gpr, u₁.gpr, u₂.mem, u₁.mem, hI.img _ hq]
    refine ⟨by rw [m₃.rd, u₂.rd, u₁.rd, hI.rd], by rw [m₃.wr, u₂.wr, u₁.wr, hI.wr],
      by rw [m₃.sp, u₂.sp, u₁.sp, hI.sp], fun r hr => ?_, ?_, fun q hq' => ?_⟩
    · have h12 : r ≠ .r12 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
      rw [m₃.gpr, u₂.other r h12, u₁.other r h12, hI.regs r hr]
    · rw [hm]; exact hI.frame.trans (sw_frame hfit _ hq _)
    · rw [hm, sw_write hfit hq hq']
      simp only [upd]
      split
      · rw [show sub32 0 (rot j h) = 32 - rot j h by simp only [sub32]; omega_using [hr, h0]]
      · exact hI.img q hq'

/-- Lane `t + 1` rotated as stored. -/
theorem rotLane_ok {M : Mem} {e : BitVec 32} {tt : Nat} (ht : tt + 1 < 25) {t : State}
    (hI : PInv b s₀ (Rot M e m tt) t) : WP isa (.block (rotLane (tt + 1))) t (PInv b s₀ (Rot M e m (tt + 1))) := by
  unfold rotLane
  refine WP.block_append (WP.mono (rotWord_ok A h4 (j := tt + 1) (h := 0) (by omega_using [ht]) hI) fun u hu =>
    WP.mono (rotWord_ok A h4 (j := tt + 1) (h := 1) (by omega_using [ht]) hu) fun v hv => hv.congr fun q hq => ?_)
  simp only [upd, Rot]
  by_cases c₁ : q = 2 * (tt + 1) + 1
  · subst c₁
    rw [ite_eq_left rfl, ite_eq_right (by omega_using []), ite_eq_right (by omega_using []),
      ite_eq_left (by omega_using []), show (2 * (tt + 1) + 1) / 2 = tt + 1 by omega_using [],
      show (2 * (tt + 1) + 1) % 2 = 1 by omega_using []]
    rfl
  · rw [ite_eq_right c₁]
    by_cases c₀ : q = 2 * (tt + 1) + 0
    · subst c₀
      rw [ite_eq_left rfl, ite_eq_right (by omega_using []), ite_eq_left (by omega_using []),
        show (2 * (tt + 1) + 0) / 2 = tt + 1 by omega_using [], show (2 * (tt + 1) + 0) % 2 = 0 by omega_using []]
      rfl
    · rw [ite_eq_right c₀]
      by_cases c : q / 2 ≤ tt
      · rw [ite_eq_left c, ite_eq_left (by omega_using [c])]
      · rw [ite_eq_right c, ite_eq_right (by omega_using [c, c₀, c₁])]

/-- Lanes 1 to `c` rotated as stored. -/
theorem rots_ok {M : Mem} {e : BitVec 32} : ∀ c, c < 25 → ∀ {t : State}, PInv b s₀ (Rot M e m 0) t →
    WP isa (.block ((List.range c).flatMap fun i => rotLane (i + 1))) t (PInv b s₀ (Rot M e m c)) := by
  intro c
  induction c with
  | zero => intro _ t hI; exact WP.block_nil hI
  | succ c ih =>
    intro hc t hI
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact WP.block_append (WP.mono (ih (by omega_using [hc]) hI) fun u hu => rotLane_ok A h4 hc hu)

omit A h4 in
/-- The words of lanes after `m` are zero, rotated or not. -/
theorem rot_done {M : Mem} {e : BitVec 32} {t : Nat} (ht : m ≤ t) : ∀ q < 50, Rot M e m t q = Rot M e m 24 q := by
  intro q hq
  simp only [Rot]
  rw [ite_eq_left (show q / 2 ≤ 24 by omega_using [hq])]
  by_cases c : q / 2 ≤ t
  · rw [ite_eq_left c]
  · rw [ite_eq_right c, P, ite_eq_right (by omega_using [c, ht]), ite_eq_right (by omega_using [c, ht]),
      half_zero, stw_zero]

omit A h4 in
theorem enc8 : ∀ j < 16, encodable (BitVec.ofNat 32 (8 * j)) = true := by decide

/-- Lanes `j + 1` to 16 rotated as stored, up to lane `m`. -/
theorem tailRotN_ok {M : Mem} {e : BitVec 32} (h7 : s₀.gpr .r7 = BitVec.ofNat 32 (8 * m)) (hm16 : m ≤ 16) :
    ∀ c j, j + c = 16 → j ≤ m → ∀ {t : State}, PInv b s₀ (Rot M e m j) t →
      WP isa (tailRotN c j) t (PInv b s₀ (Rot M e m 24)) := by
  intro c
  induction c with
  | zero =>
    intro j hj hjm t hI
    exact WP.block_nil (hI.congr (rot_done (by omega_using [hj, hjm, hm16])))
  | succ c ih =>
    intro j hj hjm t hI
    simp only [tailRotN]
    refine WP.seq (wp_cmp (op2_imm (enc8 j (by omega_using [hj]))) fun t₁ u₁ hz => WP.block_nil ?_)
    have hI₁ : PInv b s₀ (Rot M e m j) t₁ :=
      ⟨by rw [u₁.rd, hI.rd], by rw [u₁.wr, hI.wr], by rw [u₁.sp, hI.sp], fun r hr => by rw [u₁.gpr, hI.regs r hr],
        by rw [u₁.mem]; exact hI.frame, fun q hq => by rw [u₁.mem]; exact hI.img q hq⟩
    have hz' : t₁.z = decide (m = j) := by
      rw [hz, hI.regs _ (by simp), h7, VG.Proof.MdStream.Arm.sub_beq (by omega_using [hm16]) (by omega_using [hj])]
      exact decide_eq_decide.mpr (by omega_using [])
    refine WP.ite (!decide (m = j)) (by rw [show isa.eval .ne t₁ = some (!t₁.z) from rfl, hz']) (fun hb => ?_)
      (fun hb => ?_)
    · have hne : m ≠ j := by simpa using hb
      exact WP.seq (WP.mono (rotLane_ok A h4 (by omega_using [hj]) hI₁) fun u hu =>
        ih (j + 1) (by omega_using [hj]) (by omega_using [hjm, hne]) hu)
    · have he : m = j := by simpa using hb
      exact WP.block_nil (hI₁.congr (rot_done (by omega_using [he])))

/-- The words as stored, with the padding's last bit. -/
def Fin (M : Mem) (e : BitVec 32) (m : Nat) : Nat → BitVec 32 :=
  upd (Rot M e m 24) 33 (Rot M e m 24 33 ^^^ (0x80000000 : BitVec 32).rotateLeft (rot 16 1))

theorem topBit_ok {M : Mem} {e : BitVec 32} {t : State} (hI : PInv b s₀ (Rot M e m 24) t) :
    WP isa (.block topBit) t (PInv b s₀ (Fin M e m)) := by
  have hfit := A.fit
  have t4 : t.gpr .r4 = b := by rw [hI.regs _ (by simp), h4]
  have ea : State.addr (t.gpr .r4 + BitVec.ofNat 32 (Impl.SlhDsa.Arm.Thash4.oPs + Impl.Sha3.Arm.wOff 16 1)) =
      sw b 33 := by
    rw [t4]; rfl
  have hin : InRegions t.wr (sw b 33) 4 := (A.congr hI.rd hI.wr).sw_in (by decide)
  unfold topBit
  refine wp_ldr (by decide) ea ⟨_, (hin.choose_spec.1 |> List.mem_append_right _), hin.choose_spec.2⟩
    fun t₁ u₁ => ?_
  refine wp_eor (op2_imm (by decide)) fun t₂ u₂ => ?_
  refine wp_str (a := sw b 33) (by decide) (by rw [u₂.other _ (by decide), u₁.other _ (by decide)]; exact ea)
    (by rw [u₂.wr, u₁.wr]; exact hin) fun t₃ m₃ => WP.block_nil ?_
  have hm : t₃.mem = t.mem.writeW (sw b 33)
      (Rot M e m 24 33 ^^^ (0x80000000 : BitVec 32).rotateLeft (rot 16 1)) := by
    rw [m₃.mem, u₂.gpr, u₁.gpr, u₂.mem, u₁.mem, hI.img _ (by decide)]
  refine ⟨by rw [m₃.rd, u₂.rd, u₁.rd, hI.rd], by rw [m₃.wr, u₂.wr, u₁.wr, hI.wr],
    by rw [m₃.sp, u₂.sp, u₁.sp, hI.sp], fun r hr => ?_, ?_, fun q hq => ?_⟩
  · have h12 : r ≠ .r12 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [m₃.gpr, u₂.other r h12, u₁.other r h12, hI.regs r hr]
  · rw [hm]; exact hI.frame.trans (sw_frame hfit _ (by decide) _)
  · rw [hm, sw_write hfit (by decide) hq]
    simp only [Fin, upd]
    split
    · rfl
    · exact hI.img q hq

end

theorem xor_zero' {w : Nat} (x : BitVec w) : x ^^^ 0 = x := by simp

/-- The padding's last bit, as stored. -/
theorem stw_top : stw (0x8000000000000000 : Lane) 16 1 = (0x80000000 : BitVec 32).rotateLeft (rot 16 1) ∧
    stw (0x8000000000000000 : Lane) 16 0 = 0 := by decide

/-- `Fin`: the padded state, as stored. -/
theorem fin_eq {M : Mem} {e : BitVec 32} {m : Nat} (hm16 : m ≤ 16) (q : Nat) (hq : q < 50) :
    Fin M e m q = stw (if q / 2 < m then ML M e (q / 2) else padLane m (q / 2)) (q / 2) (q % 2) := by
  have r24 : Rot M e m 24 q = stw (P M e m (q / 2)) (q / 2) (q % 2) := by
    simp only [Rot]; rw [ite_eq_left (by omega_using [hq])]
  simp only [Fin, upd]
  by_cases c₁ : q = 33
  · subst c₁
    rw [ite_eq_left rfl, ite_eq_right (by omega_using [hm16]), r24]
    show stw (P M e m 16) 16 1 ^^^ _ = stw (padLane m 16) 16 1
    rw [padLane, P, ite_eq_right (show ¬ 16 < m by omega_using [hm16]), ite_eq_left (show (16 : Nat) = 16 from rfl),
      stw_xor, stw_top.1]
  · rw [ite_eq_right c₁, r24]
    by_cases c₂ : q / 2 < m
    · rw [ite_eq_left c₂, P, ite_eq_left c₂]
    · rw [ite_eq_right c₂, P, ite_eq_right c₂, padLane]
      by_cases c₃ : q / 2 = 16
      · have h0 : q % 2 = 0 := by omega_using [c₁, c₃]
        rw [ite_eq_left c₃, stw_xor, c₃, h0, stw_top.2, xor_zero']
      · rw [ite_eq_right c₃, xor_zero']


/-! ## The absorption -/

theorem halves_1f : half 0 (0x1f : Lane) = 7 ∧ half 1 (0x1f : Lane) = 3 := by decide

theorem rot0_eq {M : Mem} {e : BitVec 32} {m : Nat} (q : Nat) :
    Rot M e m 0 q = half (q % 2) (P M e m (q / 2)) := by
  simp only [Rot]
  split
  · rename_i h; rw [show q / 2 = 0 by omega_using [h], stw_lane0]
  · rfl

/-- After the loop: `r5` and `r7` back, SHAKE's suffix in lane `m`, and
lanes 1 to `lo n` rotated as stored. -/
theorem absorbPost_ok {n m : Nat} (hn : n = 16 ∨ n = 24 ∨ n = 32) (hm : lo n ≤ m) (hm16 : m ≤ 16)
    {b E : BitVec 32} {lb le oe : Nat} {s₀ : State} (A : Area b E lb le oe m s₀) (h4 : s₀.gpr .r4 = b)
    (h5 : s₀.gpr .r5 = E + BitVec.ofNat 32 oe) (h7 : s₀.gpr .r7 = BitVec.ofNat 32 (8 * m)) {t : State}
    (hI : SInv n m b E oe s₀ m t) :
    WP isa (.block (absorbPost n)) t (PInv b s₀ (Rot s₀.mem (E + BitVec.ofNat 32 oe) m (lo n))) := by
  have hfit := A.fit
  have hlo : 8 ≤ lo n ∧ lo n ≤ 12 := by rcases hn with rfl | rfl | rfl <;> decide
  have At : Area b E lb le oe m t := A.congr hI.rd hI.wr
  unfold absorbPost
  refine WP.block_append ?_
  refine wp_sub (op2_reg _ _) fun t₁ u₁ => wp_sub (op2_imm (by decide)) fun t₂ u₂ => wp_sub (op2_reg _ _)
    fun t₃ u₃ => wp_mov (op2_imm (by decide)) fun t₄ u₄ => ?_
  have hlr : t₄.gpr .lr = b + BitVec.ofNat 32 (200 + 8 * m) := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hI.lr]
  have h2m : 2 * m + 1 < 50 := by omega_using [hm16]
  refine wp_str (a := sw b (2 * m)) (by decide)
    (by rw [hlr, Offset.add_add, sw, wordAddr, show 200 + 8 * m + 0 = 4 * (50 + 2 * m) by omega_using []])
    (by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr]; exact At.sw_in (by omega_using [h2m])) fun t₅ m₅ => ?_
  refine wp_mov (op2_imm (by decide)) fun t₆ u₆ => ?_
  refine wp_str (a := sw b (2 * m + 1)) (by decide)
    (by rw [u₆.other _ (by decide), m₅.gpr, hlr, Offset.add_add, sw, wordAddr,
      show 200 + 8 * m + 4 = 4 * (50 + (2 * m + 1)) by omega_using []])
    (by rw [u₆.wr, m₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]; exact At.sw_in h2m) fun t₇ m₇ => WP.block_nil ?_
  refine rots_ok A h4 (lo n) (by omega_using [hlo]) ?_
  have hm7 : t₇.mem = (t.mem.writeW (sw b (2 * m)) (7 : BitVec 32)).writeW (sw b (2 * m + 1)) (3 : BitVec 32) := by
    rw [m₇.mem, u₆.gpr, u₆.mem, m₅.mem, u₄.gpr, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have e7 : t₂.gpr .r7 = BitVec.ofNat 32 (8 * m) := by
    rw [u₂.gpr, u₁.gpr, hI.lr, hI.r4, Offset.add_sub_cancel_left]
    show BitVec.ofNat 32 (200 + 8 * m) - BitVec.ofNat 32 200 = _
    rw [VG.Proof.MdStream.Arm.sub_ofNat (by omega_using []), show 200 + 8 * m - 200 = 8 * m by omega_using []]
  have g : ∀ r, r ≠ .r5 → r ≠ .r7 → r ≠ .r12 → t₇.gpr r = t.gpr r := fun r h5' h7' h12 => by
    rw [m₇.gpr, u₆.other r h12, m₅.gpr, u₄.other r h12, u₃.other r h5', u₂.other r h7', u₁.other r h7']
  refine ⟨by rw [m₇.rd, u₆.rd, m₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd, hI.rd],
    by rw [m₇.wr, u₆.wr, m₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr, hI.wr],
    by rw [m₇.sp, u₆.sp, m₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp, hI.sp], fun r hr => ?_, ?_, fun q hq => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · rw [g _ (by decide) (by decide) (by decide), hI.r4, h4]
    · rw [m₇.gpr, u₆.other _ (by decide), m₅.gpr, u₄.other _ (by decide), u₃.gpr, e7, u₂.other _ (by decide),
        u₁.other _ (by decide), hI.r5, h5, ← Offset.add_add, BitVec.add_sub_cancel]
    · rw [g _ (by decide) (by decide) (by decide), hI.r6]
    · rw [m₇.gpr, u₆.other _ (by decide), m₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), e7, h7]
    · rw [g _ (by decide) (by decide) (by decide), hI.r8]
  · rw [hm7]
    exact (hI.frame.trans (sw_frame hfit _ (by omega_using [h2m]) _)).trans (sw_frame hfit _ h2m _)
  · rw [hm7, sw_write hfit h2m hq, rot0_eq]
    simp only [upd]
    split
    · rename_i e; subst e
      rw [show (2 * m + 1) / 2 = m by omega_using [], show (2 * m + 1) % 2 = 1 by omega_using [], P,
        ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl, halves_1f.2]
    · rename_i c₁
      rw [sw_write hfit (by omega_using [h2m]) hq]
      simp only [upd]
      split
      · rename_i e; subst e
        rw [show 2 * m / 2 = m by omega_using [], show 2 * m % 2 = 0 by omega_using [], P,
          ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl, halves_1f.1]
      · rename_i c₀
        by_cases c : q < 2 * m
        · rw [hI.low q (by omega_using [c]), P, ite_eq_left (show q / 2 < m by omega_using [c])]
        · rw [hI.high q hq (by omega_using [c, hm]) (by omega_using [c]), P,
            ite_eq_right (show ¬ q / 2 < m by omega_using [c]), ite_eq_right (show ¬ q / 2 = m by omega_using [c, c₀, c₁]),
            half_zero]

/-- `absorbS n`: the padded state of the message of `8 m` bytes at `E + oe`,
interleaved, at `b + 200`. -/
theorem absorbS_ok {n m : Nat} (hn : n = 16 ∨ n = 24 ∨ n = 32) (hm : lo n ≤ m) (hm16 : m ≤ 16)
    {b E : BitVec 32} {lb le oe : Nat} {s : State} (A : Area b E lb le oe m s) (h4 : s.gpr .r4 = b)
    (h5 : s.gpr .r5 = E + BitVec.ofNat 32 oe) (h7 : s.gpr .r7 = BitVec.ofNat 32 (8 * m)) :
    WP isa (absorbS n) s fun t =>
      (∀ j < 25, ∀ h < 2, t.mem.readW (wordAddr b (50 + (2 * j + h))) 32 =
        stw (if j < m then ML s.mem (E + BitVec.ofNat 32 oe) j else padLane m j) j h) ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ (∀ r ∈ [Reg.r4, .r5, .r6, .r7, .r8], t.gpr r = s.gpr r) ∧
      Frame [⟨State.addr b, 400⟩] s.mem t.mem := by
  have hlo : 8 ≤ lo n ∧ lo n ≤ 12 := by rcases hn with rfl | rfl | rfl <;> decide
  have hlb := A.hlb
  have hle := A.hle
  unfold absorbS absorbPre
  refine WP.seq (WP.block_append ?_)
  · have hok : Ok cfgZ s :=
      Proof.Sha3.Arm.ok_offs (c := cfgZ) (lb := lb) (le := le) (ob := 0) (oe := oe)
        (by show s.gpr .r4 = b + BitVec.ofNat 32 0; rw [h4]; simp)
        h5 A.hB A.hE A.fB A.fE (by show 0 + 4 * 100 ≤ lb; omega_using [hlb]) (by show oe + 4 * 0 ≤ le; omega_using [hle])
        A.d
    obtain ⟨s₁, hs₁, hz₁, hm₁, rd₁, wr₁, sp₁, g₁, f₁⟩ := zeroPre_ok hn hok
    refine WP.of_runBlock ⟨s₁, hs₁, wp_add (op2_imm (by decide)) fun s₂ u₂ => WP.block_nil ?_⟩
    have g : ∀ r ∈ [Reg.r2, .r3, .r4, .r5, .r6, .r7, .r8], s₂.gpr r = s.gpr r := fun r hr => by
      have hl : r ≠ .lr ∧ r ∈ [Reg.r2, .r3, .r4, .r5, .r6, .r7, .r8, .lr] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [u₂.other r hl.1, g₁ r hl.2]
    rw [h4] at hz₁ f₁
    have hI₀ : SInv n m b E oe s 0 s₂ := ⟨by rw [u₂.rd, rd₁], by rw [u₂.wr, wr₁],
      by rw [u₂.sp, sp₁], by rw [g _ (by simp), h4], by rw [g _ (by simp), h5, Nat.mul_zero, Nat.add_zero],
      by rw [g _ (by simp)], by rw [g _ (by simp), h7, Nat.sub_zero], by rw [g _ (by simp)],
      by rw [u₂.gpr, g₁ _ (by simp), h4, Nat.mul_zero, Nat.add_zero]; rfl,
      ⟨by rw [u₂.other _ (by decide)]; exact hm₁.1, by rw [u₂.other _ (by decide)]; exact hm₁.2.1,
        by rw [u₂.other _ (by decide)]; exact hm₁.2.2.1, by rw [u₂.other _ (by decide)]; exact hm₁.2.2.2.1,
        by rw [u₂.other _ (by decide)]; exact hm₁.2.2.2.2⟩,
      fun q hq => absurd hq (by omega_using [hq]), fun q hq h₁ _ => by
        rw [u₂.mem, show q = 2 * lo n + (q - 2 * lo n) by omega_using [h₁]]
        exact hz₁ _ (by omega_using [hq, h₁]), by rw [u₂.mem]; exact f₁⟩
    refine WP.seq (WP.mono (msgLoop_ok (by omega_using [hlo, hm]) hm16 A hI₀) fun t₁ h₁ => ?_)
    refine WP.seq (WP.mono (absorbPost_ok hn hm hm16 A h4 h5 h7 h₁) fun t₂ h₂ => ?_)
    refine WP.seq (WP.mono (tailRotN_ok A h4 h7 hm16 (16 - lo n) (lo n) (by omega_using [hlo]) hm h₂)
      fun t₃ h₃ => ?_)
    refine WP.mono (topBit_ok A h4 h₃) fun t₄ h₄ => ⟨fun j hj h hh => ?_, h₄.rd, h₄.wr, h₄.sp, h₄.regs, h₄.frame⟩
    rw [show wordAddr b (50 + (2 * j + h)) = sw b (2 * j + h) from rfl, h₄.img _ (by omega_using [hj, hh]),
      fin_eq hm16 _ (by omega_using [hj, hh]), show (2 * j + h) / 2 = j by omega_using [hh],
      show (2 * j + h) % 2 = h by omega_using [hh]]

end VG.Proof.SlhDsa.Arm.Thash4
