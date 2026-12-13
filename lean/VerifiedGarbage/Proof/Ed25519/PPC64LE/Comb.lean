module

-- separate module: its proofs build in parallel with `Encode`'s, which `ScalarBase` also imports
public import VerifiedGarbage.Impl.Ed25519.PPC64LE.Comb
public import VerifiedGarbage.Proof.Ed25519.PPC64LE.WindowDigit
public import VerifiedGarbage.Proof.Ed25519.PPC64LE.Packed
public import VerifiedGarbage.Proof.Ed25519.PPC64LE.PointPowers
public import VerifiedGarbage.Proof.Ed25519.CombDigits
public import VerifiedGarbage.Proof.Ed25519.Group.Extended
public import VerifiedGarbage.Proof.X25519.PPC64LE.Field
public import VerifiedGarbage.Proof.X25519.PPC64LE.Instr
import VerifiedGarbage.Proof.Ed25519.ScalarBytes
import VerifiedGarbage.Proof.Ed25519.PPC64LE.PointMul
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Framework.PPC64LE.Interleave
import VerifiedGarbage.Proof.Framework.PPC64LE.CallOf
public import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Impl.Ed25519.PPC64LE.ScalarBase
public import VerifiedGarbage.Spec.Ed25519.Contract
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.PPC64LE.Consts
public import VerifiedGarbage.Proof.Framework.PPC64LE.StackScratchConsts
public import VerifiedGarbage.Proof.Framework.PPC64LE.Call
public import VerifiedGarbage.Proof.Framework.PPC64LE.Inline

/-! ### `Ed25519.PPC64LE.BaseContract`, which this module and modules that import it used -/

section

/-!
# `vg_ed25519_scalar_base` on PPC64LE: its contract

As on RISC-V (`Proof/Ed25519/RISCV64/Comb.lean`): the precondition by register
(`BasePre`), with the comb's table, the static `combSym`, at `TBL`; the contract of the
internal function (`baseRV`), and what its proof gives (`BaseOk`, proven by
`ScalarBase.lean`'s `base_ok`), so that the functions that call it need not import the comb's
proofs; the table's facts under `abi.withConsts combConsts` (`tbl_of_consts`,
`rd_of_consts`), the precondition on entry to a call (`basePre_call`), and that a
contract by register without the table implies one under `abi.withConsts combConsts`
(`consts_implies`).
-/

@[expose] public section

namespace VG.Proof.Ed25519.PPC64LE

open VG VG.PPC64LE VG.Impl.Ed25519.PPC64LE
open VG.Spec.Ed25519 (bytesAt)

/-- The region of the comb's tables at `T`. -/
abbrev TBL (T : Addr) : Region := ⟨T, 24576⟩

/-- The precondition, by register: `out` in `r3`, `scalar` in `r4`, `scratch` in `r5`. -/
structure BasePre (s : State) : Prop where
  rd : s.rd = [⟨s.gpr .r4, 32⟩, TBL (s.syms combSym)]
  wr : s.wr = [⟨s.gpr .r3, 32⟩, ⟨s.gpr .r5, 8192⟩]
  out_ws : (⟨s.gpr .r3, 32⟩ : Region).Disjoint ⟨s.gpr .r5, 8192⟩
  sc_ws : (⟨s.gpr .r4, 32⟩ : Region).Disjoint ⟨s.gpr .r5, 8192⟩
  tfit : (s.syms combSym).toNat + 24576 ≤ 2 ^ 64
  words : ∀ q < 32 * 96, s.mem.readW (s.syms combSym + BitVec.ofNat 64 (8 * q)) 64 = combWord q
  tbl_ws : (TBL (s.syms combSym)).Disjoint ⟨s.gpr .r5, 8192⟩

/-- `vg_ed25519_scalar_base`'s contract by register, an internal function's: `BasePre`. -/
def baseRV : Contract isa where
  pre := BasePre
  post s s' := bytesAt s'.mem (s.gpr .r3) 32 = Spec.Ed25519.scalarBase (bytesAt s.mem (s.gpr .r4) 32)
  pub s₁ s₂ := s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.gpr .r5 = s₂.gpr .r5 ∧ s₁.sp = s₂.sp ∧
    s₁.syms combSym = s₂.syms combSym

/-- What the proof of `vg_ed25519_scalar_base` gives. -/
def BaseOk : Prop := ∀ s, baseRV.pre s → ∃ t s', Exec isa scalarBase s t s' ∧ abiPreserved s s' ∧ baseRV.post s s'

theorem combWords_length : combWords.length = 32 * 96 := by simp [combWords]

theorem combWords_getD {q : Nat} (hq : q < 32 * 96) : combWords.getD q 0 = combWord q := by
  simp [combWords, hq]

/-- What `abi.withConsts [(combSym, ws)]` says of the comb's table, for words `ws` of `combWord`. -/
theorem tbl_of_consts' {st : Nat} {s : State} {ws : List (BitVec 64)} (hl : ws.length = 32 * 96)
    (hg : ∀ q < 32 * 96, ws.getD q 0 = combWord q) (h : ConstsOk [(combSym, ws)] st s) :
    TBL (s.syms combSym) ∈ s.rd ∧ (s.syms combSym).toNat + 24576 ≤ 2 ^ 64 ∧
      (∀ q < 32 * 96, s.mem.readW (s.syms combSym + BitVec.ofNat 64 (8 * q)) 64 = combWord q) ∧
      (∀ r ∈ s.wr, (TBL (s.syms combSym)).Disjoint r) ∧
      ∀ r ∈ PPC64LE.abi.reserved st s, (TBL (s.syms combSym)).Disjoint r := by
  have hrd := h.mem_rd List.mem_cons_self
  have hfit := h.fit List.mem_cons_self
  have hd : (∀ r ∈ s.wr, Region.Disjoint ⟨s.syms combSym, 8 * ws.length⟩ r) ∧
      ∀ r ∈ PPC64LE.abi.reserved st s, Region.Disjoint ⟨s.syms combSym, 8 * ws.length⟩ r :=
    (h.2.2.1 _ List.mem_cons_self).2
  rw [hl] at hrd hfit hd
  refine ⟨hrd, hfit, fun q hq => ?_, hd.1, hd.2⟩
  rw [h.readW List.mem_cons_self (by rw [hl]; exact hq), hg q hq]

/-- What `abi.withConsts combConsts` says of the comb's table. -/
theorem tbl_of_consts {st : Nat} {s : State} (h : ConstsOk combConsts st s) :
    TBL (s.syms combSym) ∈ s.rd ∧ (s.syms combSym).toNat + 24576 ≤ 2 ^ 64 ∧
      (∀ q < 32 * 96, s.mem.readW (s.syms combSym + BitVec.ofNat 64 (8 * q)) 64 = combWord q) ∧
      (∀ r ∈ s.wr, (TBL (s.syms combSym)).Disjoint r) ∧
      ∀ r ∈ PPC64LE.abi.reserved st s, (TBL (s.syms combSym)).Disjoint r :=
  tbl_of_consts' combWords_length (fun _ hq => combWords_getD hq) h

/-- The readable regions under `abi.withConsts [(combSym, ws)]`: those without it, then the table. -/
theorem rd_of_consts' {st : Nat} {s : State} {ws : List (BitVec 64)} {L : List Region}
    (hl : ws.length = 32 * 96) (h : ConstsOk [(combSym, ws)] st s)
    (hL : s.rd.take (s.rd.length - 1) = L) : s.rd = L ++ [TBL (s.syms combSym)] := by
  have h1 := h.1
  simp only [List.length_singleton, constRegs, Abi.constRegions, List.map_cons, List.map_nil, hl] at h1
  calc s.rd = s.rd.take (s.rd.length - 1) ++ s.rd.drop (s.rd.length - 1) := (List.take_append_drop _ _).symm
    _ = L ++ [TBL (s.syms combSym)] := by rw [hL, h1]

theorem rd_of_consts {st : Nat} {s : State} {L : List Region} (h : ConstsOk combConsts st s)
    (hL : s.rd.take (s.rd.length - 1) = L) : s.rd = L ++ [TBL (s.syms combSym)] :=
  rd_of_consts' combWords_length h hL

/-- `BasePre` on entry to a call of `vg_ed25519_scalar_base`. -/
theorem basePre_call {t : State} {o p w T : Addr} (h3 : t.gpr .r3 = o) (h4 : t.gpr .r4 = p)
    (h5 : t.gpr .r5 = w) (hsy : t.syms combSym = T)
    (oW : (⟨o, 32⟩ : Region).Disjoint ⟨w, 8192⟩) (pW : (⟨p, 32⟩ : Region).Disjoint ⟨w, 8192⟩)
    (tfit : T.toNat + 24576 ≤ 2 ^ 64)
    (words : ∀ q < 32 * 96, t.mem.readW (T + BitVec.ofNat 64 (8 * q)) 64 = combWord q)
    (tW : (TBL T).Disjoint ⟨w, 8192⟩) :
    BasePre (t.callEntry.withRegions [⟨p, 32⟩, TBL T] [⟨o, 32⟩, ⟨w, 8192⟩]) := by
  have e3 : (t.callEntry.withRegions [⟨p, 32⟩, TBL T] [⟨o, 32⟩, ⟨w, 8192⟩]).gpr .r3 = o := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), h3]
  have e4 : (t.callEntry.withRegions [⟨p, 32⟩, TBL T] [⟨o, 32⟩, ⟨w, 8192⟩]).gpr .r4 = p := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), h4]
  have e5 : (t.callEntry.withRegions [⟨p, 32⟩, TBL T] [⟨o, 32⟩, ⟨w, 8192⟩]).gpr .r5 = w := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), h5]
  have es : (t.callEntry.withRegions [⟨p, 32⟩, TBL T] [⟨o, 32⟩, ⟨w, 8192⟩]).syms combSym = T := hsy
  have em : (t.callEntry.withRegions [⟨p, 32⟩, TBL T] [⟨o, 32⟩, ⟨w, 8192⟩]).mem = t.mem := rfl
  exact ⟨by rw [e4, es]; rfl, by rw [e3, e5]; rfl, by rw [e3, e5]; exact oW,
    by rw [e4, e5]; exact pW, by rw [es]; exact tfit,
    fun q hq => by rw [em, es]; exact words q hq, by rw [es, e5]; exact tW⟩

/-- A contract by register `kR` without the comb's table implies the signature's contract under
`abi`; so does it with the table, under `abi.withConsts combConsts`. -/
theorem consts_implies {kR : Contract isa} {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {st : Nat}
    (h : kR.Implies (sig.contract abi pre post wa st))
    (hpost : ∀ s s', kR.post s s' → kR.post (stripConsts combConsts s) s')
    (hpub : ∀ s₁ s₂, kR.pub (stripConsts combConsts s₁) (stripConsts combConsts s₂) → kR.pub s₁ s₂)
    (hsat : ∃ s, (sig.contract (abi.withConsts combConsts) pre post wa st).pre s) :
    Contract.Implies (M := isa)
      { pre := fun s => kR.pre (stripConsts combConsts s) ∧ ConstsOk combConsts st s
        post := kR.post
        pub := fun s₁ s₂ => kR.pub s₁ s₂ ∧ s₁.syms combSym = s₂.syms combSym }
      (sig.contract (abi.withConsts combConsts) pre post wa st) where
  pre _ hs := ⟨h.pre _ (pre_consts.mp hs).1, (pre_consts.mp hs).2⟩
  post s s' hs hp := post_consts.mpr (post_stripConsts.mp (h.post (stripConsts combConsts s) s'
    (pre_consts.mp hs).1 (hpost s s' hp)))
  pub s₁ s₂ h₁ h₂ hp := ⟨hpub _ _ (h.pub (stripConsts combConsts s₁) (stripConsts combConsts s₂)
      (pre_consts.mp h₁).1 (pre_consts.mp h₂).1 (pub_stripConsts.mpr (pub_consts.mp hp).1)),
    (pub_consts.mp hp).2 _ List.mem_cons_self⟩
  sat := hsat

end VG.Proof.Ed25519.PPC64LE

end

end

/-!
# Ed25519's base-point multiplication on PPC64LE: the comb

What `combMultiply` computes, a comb of two passes over 32 tables (`Impl/Ed25519/PPC64LE/Comb.lean`).

*The digits.* `combCopy` leaves digit `i`'s nibble `n` of the scalar at `p`, `nibAt` (the
nibble of byte `i / 2`, its high one for odd `i`), at byte `SCAL + i` of the working space
(`combCopy_ok`). The digit of step `j ≤ 64` is the byte `dIdx j` (nibble `sIdx j` for
`j < 64`, a byte before the copy for the step after the last); `combDigit` leaves the mask of
its sign (all ones for a byte below 8) at byte `SGN`, in `maskReg 0 … 7` the masks of the
magnitudes, all ones exactly for `magOf`, the magnitude of the byte less 8, and in `r31` 1
exactly for the magnitude 0 (`combDigit_ok`), for any byte, so that the step after the last,
whose entry no step adds, runs the same code.

*The selection* leaves the doublewords `selV` of the entry of the magnitude in slots 4–6
(`combSelect_ok`), entry `a`'s of `combCached` for `a ≤ 8` (`sel_env`).

*The step* (`combStep_ok`) negates the entry selected before it (`combNeg_ok`), decodes the
next digit, runs the addition's first half, then the second woven with the next selection:
the two are independent (`addSelect_indep`, by evaluating their footprints), so the woven
block runs as the second half and then the selection (`Interleave.weave_tab`, from the
table's being apart from the working space, `tabApart_of`). After step 31 it doubles four
times (`combDbls_ok`). The accumulator holds `accV S j` times `B` after `j` steps, and
`accV S 64 = S` modulo the group's order (`accV_64`), since four doublings of the start are
`[17 G]B` (`combStart_16`, by evaluating both points).
-/

@[expose] public section

namespace VG.Proof.Ed25519.PPC64LE

open VG VG.PPC64LE VG.Impl.Ed25519 VG.Impl.Ed25519.PPC64LE VG.Proof.X25519.PPC64LE
open VG.Proof.X25519 (sel)

/-! ## Instructions -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem comb_ld {t n : Reg} {off : Nat} {a : Addr}
    (hn : n ≠ .r0) (ho : off < 2 ^ 15 ∧ off % 4 = 0) (ha : s.gpr n + BitVec.ofNat 64 off = a)
    (hin : InRegions (s.rd ++ s.wr) a 8) (k : ∀ s', Upd s s' t (s.mem.readW a 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.load .d t n off :: is)) s Q := by
  refine WP.cons (s' := s.write t (s.mem.readW a 64)) ?_ (k _ (Upd.write _ _ _))
  rw [exec_load_d hn ho (by rw [ha]; exact hin), ha]

theorem comb_std {t n : Reg} {off : Nat} {a : Addr}
    (hn : n ≠ .r0) (ho : off < 2 ^ 15 ∧ off % 4 = 0) (ha : s.gpr n + BitVec.ofNat 64 off = a)
    (hout : InRegions s.wr a 8) (k : ∀ s', Mupd s s' (s.mem.writeW a (s.gpr t)) → WP isa (.block is) s' Q) :
    WP isa (.block (.store .d t n off :: is)) s Q := by
  refine WP.cons (s' := { s with mem := s.mem.writeW a (s.gpr t) }) ?_ (k _ ⟨rfl, rfl, rfl, rfl, rfl⟩)
  rw [exec_store_d hn ho (by rw [ha]; exact hout), ha]

theorem comb_or {d n m : Reg} (k : ∀ s', Upd s s' d (s.gpr n ||| s.gpr m) → WP isa (.block is) s' Q) :
    WP isa (.block (.logic .or d n m :: is)) s Q :=
  WP.cons exec_logic (k _ (Upd.write _ _ _))

theorem comb_lsr {d n : Reg} {sh : Nat} (h : sh < 64)
    (k : ∀ s', Upd s s' d (s.gpr n >>> sh) → WP isa (.block is) s' Q) :
    WP isa (.block (.lsr .d d n sh :: is)) s Q :=
  WP.cons (exec_lsr_d h) (k _ (Upd.write _ _ _))

theorem comb_adrSym {d : Reg} {name : String} (hd : d ≠ .r0)
    (k : ∀ s', Upd s s' d (s.syms name) → s'.syms = s.syms → WP isa (.block is) s' Q) :
    WP isa (.block (.adrSym d name :: is)) s Q := by
  obtain u := Upd.write s d (s.syms name)
  exact WP.cons (exec_adrSym hd) (k _ ⟨u.gpr, u.other, u.mem, u.rd, u.wr, u.sp⟩ rfl)

end

/-! ## The digits -/

/-- Byte `d` of the working space at `b`, as a number. -/
def byteAt (m : Mem) (b : Addr) (d : Nat) : Nat := (m (b + BitVec.ofNat 64 d)).toNat

/-- Byte `i` of the scalar's nibbles in the working space at `b`. -/
def nibC (m : Mem) (b : Addr) (i : Nat) : Nat := byteAt m b (SCAL + i)

/-- The magnitude of the digit `n - 8`. -/
def magOf (n : Nat) : Nat := if n < 8 then 8 - n else n - 8

theorem magOf_lt {n : Nat} (hn : n < 256) : magOf n < 256 := by
  unfold magOf; split <;> omega_arith

/-- All ones for `true`, zero for `false`. -/
def maskB (b : Bool) : BitVec 64 := if b then BitVec.allOnes 64 else 0

private theorem mask_fact : ∀ a < 256, ∀ k < 8,
    BitVec.ofNat 64 0 - (((BitVec.ofNat 64 a ^^^ (BitVec.ofNat 16 (k + 1)).setWidth 64) - BitVec.ofNat 64 1) >>> 63) =
      maskB (decide (a = k + 1)) := by decide +kernel

private theorem sign_fact : ∀ n < 256,
    BitVec.ofNat 64 0 - ((BitVec.ofNat 64 n - BitVec.ofNat 64 8) >>> 63) = maskB (decide (n < 8)) ∧
      ((BitVec.ofNat 64 n - BitVec.ofNat 64 8) ^^^ maskB (decide (n < 8))) - maskB (decide (n < 8)) =
        BitVec.ofNat 64 (magOf n) := by decide +kernel

private theorem identity_fact : ∀ a < 256,
    (BitVec.ofNat 64 a - BitVec.ofNat 64 1) >>> 63 = BitVec.ofNat 64 (if a = 0 then 1 else 0) := by decide +kernel

/-- The byte the digit of step `j ≤ 64` reads: `SCAL + 2 (j mod 32) + 1 - j / 32` (byte
`SCAL - 1` for the step after the last). -/
def dIdx (j : Nat) : Nat := SCAL + 2 * (j % 32) + 1 - j / 32

/-- The nibble the digit of step `k < 64` reads: `2 (k mod 32) + 1 - k / 32`. -/
def sIdx (k : Nat) : Nat := 2 * (k % 32) + 1 - k / 32

private theorem dIdx_fact : ∀ j ≤ 64,
    ((BitVec.ofNat 64 j &&& BitVec.ofNat 64 31) + (BitVec.ofNat 64 j &&& BitVec.ofNat 64 31) + BitVec.ofNat 64 1 -
      BitVec.ofNat 64 j >>> 5) + BitVec.ofNat 64 1152 = BitVec.ofNat 64 (dIdx j) := by decide +kernel

theorem dIdx_eq {j : Nat} (hj : j < 64) : dIdx j = SCAL + sIdx j := by
  simp only [dIdx, sIdx, SCAL]; omega_arith

theorem sIdx_lt {k : Nat} (hk : k < 64) : sIdx k < 64 := by simp only [sIdx]; omega_arith

theorem dIdx_le {j : Nat} (hj : j ≤ 64) : 1151 ≤ dIdx j ∧ dIdx j < 1216 := by
  simp only [dIdx, SCAL]; omega_arith

/-- The mask registers. -/
abbrev maskRegs : List Reg := [.r14, .r17, .r18, .r19, .r26, .r28, .r29, .r30]

private theorem maskReg_fact : ∀ k < 8,
    maskReg k ≠ .r0 ∧ maskReg k ≠ .r3 ∧ maskReg k ≠ .r12 ∧ maskReg k ≠ .r31 ∧ maskReg k ∈ maskRegs := by
  decide

private theorem maskReg_ne : ∀ k < 8, ∀ k' < 8, k' ≠ k → maskReg k' ≠ maskReg k := by
  decide

/-- The masks of the magnitudes, from the magnitude `a` in `r3` and zero in `r0`. -/
structure MaskInv (s₀ : State) (a : Nat) (k : Nat) (s : State) : Prop where
  rest : Rest maskRegs s₀ s
  mem : s.mem = s₀.mem
  masks : ∀ k' < k, s.gpr (maskReg k') = maskB (decide (a = k' + 1))

theorem combMasks_ok {s₀ : State} {a : Nat} (ha : a < 256) (h0 : s₀.gpr .r0 = BitVec.ofNat 64 0)
    (h3 : s₀.gpr .r3 = BitVec.ofNat 64 a) :
    WP isa (.block ((List.range 8).flatMap combMask)) s₀ (MaskInv s₀ a 8) := by
  refine wp_range_flatMap (M := isa) (MaskInv s₀ a) (fun k s hk h => ?_) 8 (Nat.le_refl _) s₀
    ⟨Rest.refl _ _, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain m := maskReg_fact k hk
  obtain g0 : s.gpr .r0 = BitVec.ofNat 64 0 := (h.rest.gpr _ (by decide)).trans h0
  obtain g3 : s.gpr .r3 = BitVec.ofNat 64 a := (h.rest.gpr _ (by decide)).trans h3
  unfold combMask
  refine WP.cons exec_xori ?_
  refine wp_subi m.1 (by decide) fun s₂ u₂ => comb_lsr (by decide) fun s₃ u₃ => wp_sub fun s₄ u₄ => WP.block_nil ?_
  obtain u₁ := Upd.write s (maskReg k) (s.gpr .r3 ^^^ (BitVec.ofNat 16 (k + 1)).setWidth 64)
  obtain hr : ∀ {t t' : State} {v : BitVec 64}, Upd t t' (maskReg k) v → Rest maskRegs t t' :=
    fun u => u.rest m.2.2.2.2
  refine ⟨h.rest.trans ((hr u₁).trans ((hr u₂).trans ((hr u₃).trans (hr u₄)))), ?_, fun k' hk' => ?_⟩
  · rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem, h.mem]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
    · have ne := maskReg_ne k hk k' (by omega_arith) (by omega_using [hk'])
      rw [u₄.other _ ne, u₃.other _ ne, u₂.other _ ne, u₁.other _ ne]
      exact h.masks k' hk'
    · rw [u₄.gpr, u₃.other _ m.1.symm, u₂.other _ m.1.symm, u₁.other _ m.1.symm, g0,
        u₃.gpr, u₂.gpr, u₁.gpr, g3]
      exact mask_fact a ha k' hk

/-- The registers `combDigit` writes. -/
abbrev digitR : List Reg := .r0 :: .r3 :: .r12 :: .r31 :: maskRegs

theorem combDigit_ok {b : Addr} {s : State} (hc : Ctx8 b s) {j : Nat} (hj : j ≤ 64)
    (h15 : s.gpr .r15 = BitVec.ofNat 64 j) :
    WP isa (.block combDigit) s fun t =>
      Rest digitR s t ∧
      t.mem = s.mem.writeW (b + BitVec.ofNat 64 SGN) (maskB (decide (byteAt s.mem b (dIdx j) < 8))) ∧
      (∀ k < 8, t.gpr (maskReg k) = maskB (decide (magOf (byteAt s.mem b (dIdx j)) = k + 1))) ∧
      t.gpr .r31 = BitVec.ofNat 64 (if magOf (byteAt s.mem b (dIdx j)) = 0 then 1 else 0) := by
  obtain ⟨d1, d2⟩ := dIdx_le hj
  unfold combDigit
  rw [WP.block_append_iff]
  refine wp_li (by decide) fun s₁ u₁ => wp_and fun s₂ u₂ => wp_add fun s₃ u₃ => wp_addi (by decide) (by decide)
    fun s₄ u₄ => comb_lsr (by decide) fun s₅ u₅ => wp_sub fun s₆ u₆ => wp_add fun s₇ u₇ => ?_
  obtain v2 : s₂.gpr .r3 = BitVec.ofNat 64 j &&& BitVec.ofNat 64 31 := by
    rw [u₂.gpr, u₁.other _ (by decide), u₁.gpr, h15]
  obtain v4 : s₄.gpr .r3 = (BitVec.ofNat 64 j &&& BitVec.ofNat 64 31) + (BitVec.ofNat 64 j &&& BitVec.ofNat 64 31) +
      BitVec.ofNat 64 1 := by rw [u₄.gpr, u₃.gpr, v2]
  obtain v5 : s₅.gpr .r12 = BitVec.ofNat 64 j >>> 5 := by
    rw [u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), h15]
  obtain v7 : s₇.gpr .r3 = b + ((BitVec.ofNat 64 j &&& BitVec.ofNat 64 31) + (BitVec.ofNat 64 j &&& BitVec.ofNat 64 31) +
      BitVec.ofNat 64 1 - BitVec.ofNat 64 j >>> 5) := by
    rw [u₇.gpr, u₆.gpr, u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), hc.r6, u₅.other _ (by decide), v4, v5]
  obtain ea : s₇.gpr .r3 + BitVec.ofNat 64 SCAL = b + BitVec.ofNat 64 (dIdx j) := by
    rw [v7, BitVec.add_assoc, ← dIdx_fact j hj]
    rfl
  refine wp_lbz (a := b + BitVec.ofNat 64 (dIdx j)) (by decide) (by decide) ea
    (by rw [u₇.rd, u₇.wr, u₆.rd, u₆.wr, u₅.rd, u₅.wr, u₄.rd, u₄.wr, u₃.rd, u₃.wr, u₂.rd, u₂.wr, u₁.rd, u₁.wr]
        exact hc.inR (by omega_using [d2])) fun s₈ u₈ => ?_
  obtain m7 : s₇.mem = s.mem := by rw [u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  obtain hx : byteAt s.mem b (dIdx j) < 256 := (s.mem _).isLt
  obtain e8 : s₈.gpr .r3 = BitVec.ofNat 64 (byteAt s.mem b (dIdx j)) := by rw [u₈.gpr, m7]; rfl
  obtain sf := sign_fact _ hx
  refine wp_li (by decide) fun s₉ u₉ => wp_subi (by decide) (by decide) fun s₁₀ u₁₀ =>
    comb_lsr (by decide) fun s₁₁ u₁₁ => wp_sub fun s₁₂ u₁₂ => ?_
  obtain g12 : s₁₂.gpr .r12 = maskB (decide (byteAt s.mem b (dIdx j) < 8)) := by
    rw [u₁₂.gpr, u₁₁.other .r0 (by decide), u₁₀.other .r0 (by decide), u₉.gpr, u₁₁.gpr, u₁₀.gpr,
      u₉.other .r3 (by decide), e8]
    exact sf.1
  obtain r12 : Rest [.r0, .r3, .r12] s s₁₂ :=
    (u₁.rest (by decide)).trans ((u₂.rest (by decide)).trans ((u₃.rest (by decide)).trans
      ((u₄.rest (by decide)).trans ((u₅.rest (by decide)).trans ((u₆.rest (by decide)).trans
      ((u₇.rest (by decide)).trans ((u₈.rest (by decide)).trans ((u₉.rest (by decide)).trans
      ((u₁₀.rest (by decide)).trans ((u₁₁.rest (by decide)).trans (u₁₂.rest (by decide))))))))))))
  obtain m12 : s₁₂.mem = s.mem := by rw [u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem, u₈.mem, m7]
  obtain hc12 : Ctx8 b s₁₂ := hc.of_rest r12 (by decide)
  refine comb_std (a := b + BitVec.ofNat 64 SGN) (by decide) ⟨by decide, by decide⟩ (by rw [hc12.r6])
    (hc12.inW (by decide)) fun s₁₃ u₁₃ => wp_xor fun s₁₄ u₁₄ => wp_sub fun s₁₅ u₁₅ =>
    wp_subi (by decide) (by decide) fun s₁₆ u₁₆ => comb_lsr (by decide) fun s₁₇ u₁₇ => ?_
  obtain g15 : s₁₅.gpr .r3 = BitVec.ofNat 64 (magOf (byteAt s.mem b (dIdx j))) := by
    rw [u₁₅.gpr, u₁₄.gpr, u₁₄.other .r12 (by decide), u₁₃.gpr, g12, u₁₂.other .r3 (by decide),
      u₁₁.other .r3 (by decide), u₁₀.gpr, u₉.other .r3 (by decide), e8]
    exact sf.2
  obtain g17 : s₁₇.gpr .r31 = BitVec.ofNat 64 (if magOf (byteAt s.mem b (dIdx j)) = 0 then 1 else 0) := by
    rw [u₁₇.gpr, u₁₆.gpr, g15]
    exact identity_fact _ (magOf_lt hx)
  obtain g0 : s₁₇.gpr .r0 = BitVec.ofNat 64 0 := by
    rw [u₁₇.other _ (by decide), u₁₆.other _ (by decide), u₁₅.other _ (by decide), u₁₄.other _ (by decide),
      u₁₃.gpr, u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.gpr]
  obtain g3 : s₁₇.gpr .r3 = BitVec.ofNat 64 (magOf (byteAt s.mem b (dIdx j))) := by
    rw [u₁₇.other _ (by decide), u₁₆.other _ (by decide), g15]
  obtain m17 : s₁₇.mem = s.mem.writeW (b + BitVec.ofNat 64 SGN) (maskB (decide (byteAt s.mem b (dIdx j) < 8))) := by
    rw [u₁₇.mem, u₁₆.mem, u₁₅.mem, u₁₄.mem, u₁₃.mem, g12, m12]
  obtain r17 : Rest digitR s s₁₇ :=
    (r12.mono (by decide)).trans ((u₁₃.rest _).trans ((u₁₄.rest (by decide)).trans ((u₁₅.rest (by decide)).trans
      ((u₁₆.rest (by decide)).trans (u₁₇.rest (by decide))))))
  refine WP.block_nil (WP.mono (combMasks_ok (magOf_lt hx) g0 g3) fun t h => ⟨r17.trans (h.rest.mono (by decide)),
    by rw [h.mem, m17], h.masks, ?_⟩)
  rw [h.rest.gpr _ (by decide), g17]

/-! ## The selection -/

/-- The comb's tables at `T` in `s`: not wrapping around, readable, and their doublewords. -/
structure TblAt (s : State) (T : Addr) : Prop where
  fit : T.toNat + 24576 ≤ 2 ^ 64
  rd : InRegions (s.rd ++ s.wr) T 24576
  words : ∀ q < 32 * 96, s.mem.readW (T + BitVec.ofNat 64 (8 * q)) 64 = combWord q

theorem TblAt.of_frame {s t : State} {T : Addr} {L : List Region} (h : TblAt s T)
    (hr : t.rd ++ t.wr = s.rd ++ s.wr) (hf : Frame L s.mem t.mem) (hd : ∀ r ∈ L, (TBL T).Disjoint r) :
    TblAt t T :=
  ⟨h.fit, hr ▸ h.rd, fun q hq => by
    rw [← h.words q hq]
    exact hf.readW (r := TBL T) (Offset.contains_base T (by omega_using [hq]) (by omega_using [hq])) hd (by decide)⟩

/-- Doubleword `j` of coordinate `c` of the identity's `[1, 1, 0]`. -/
def idDw (c j : Nat) : Nat := if c < 2 ∧ j = 0 then 1 else 0

/-- Doubleword `j` of coordinate `c` the selection leaves for the magnitude `a` from table `i`:
the identity's for `a = 0`, entry `a`'s for `a ≤ 8`, and zero above. -/
def selV (i a c j : Nat) : Nat := if a = 0 then idDw c j else if a ≤ 8 then combDw i (a - 1) c j else 0

theorem selV_lt (i a c j : Nat) : selV i a c j < 2 ^ 64 := by
  unfold selV idDw combDw
  split
  · split <;> decide
  · split
    · exact Nat.mod_lt _ (by decide)
    · decide

/-- Doubleword `j` of coordinate `c` of entry `a ≤ 8` of table `i`, the identity's for `a = 0`. -/
def selDw (i a c j : Nat) : Nat := (combCoord (combCached i a) c).val / 2 ^ (64 * j) % 2 ^ 64

private theorem selDw_zero_fact : ∀ c < 3, ∀ j < 4,
    (combCoord ⟨1, 1, 0, 2⟩ c).val / 2 ^ (64 * j) % 2 ^ 64 = idDw c j := by
  decide

theorem selV_eq {i a c j : Nat} (ha : a ≤ 8) (hc : c < 3) (hj : j < 4) : selV i a c j = selDw i a c j := by
  unfold selV
  rcases Nat.eq_zero_or_pos a with rfl | apos
  · rw [ite_eq_left rfl, selDw]
    obtain e : combCached i 0 = ⟨1, 1, 0, 2⟩ := by unfold combCached; rfl
    rw [e]
    exact (selDw_zero_fact c hc j hj).symm
  · rw [ite_eq_right (by omega_using [apos]), ite_eq_left ha, combDw, selDw,
      show a - 1 + 1 = a by omega_using [apos]]

private theorem cand_fact (a m : Nat) (x w : BitVec 64) :
    x ||| (w &&& maskB (decide (a = m + 1))) = if a = m + 1 then x ||| w else x := by
  by_cases h : a = m + 1
  · rw [ite_eq_left h, maskB, ite_eq_left (decide_eq_true h), BitVec.and_allOnes]
  · rw [ite_eq_right h, maskB, ite_eq_right (by simp [h])]
    show x ||| (w &&& 0#64) = x
    rw [BitVec.and_zero, BitVec.or_zero]

private theorem maskReg_out : ∀ m < 8, maskReg m ∉ [Reg.r0, .r12] := by decide

/-- The registers and table the selection reads. -/
structure SelCtx (b T : Addr) (i a : Nat) (s : State) : Prop where
  ctx : Ctx8 b s
  r16 : s.gpr .r16 = T + BitVec.ofNat 64 (768 * i)
  masks : ∀ k < 8, s.gpr (maskReg k) = maskB (decide (a = k + 1))
  r31 : s.gpr .r31 = BitVec.ofNat 64 (if a = 0 then 1 else 0)
  tbl : TblAt s T
  apart : (TBL T).Disjoint ⟨b, 8192⟩

theorem SelCtx.of_rest {b T : Addr} {i a : Nat} {s t : State} (h : SelCtx b T i a s)
    (hr : Rest [.r0, .r12] s t) (hf : Frame [⟨b, 8192⟩] s.mem t.mem) : SelCtx b T i a t :=
  ⟨h.ctx.of_rest hr (by decide), (hr.gpr _ (by decide)).trans h.r16,
    fun k hk => (hr.gpr _ (maskReg_out k hk)).trans (h.masks k hk), (hr.gpr _ (by decide)).trans h.r31,
    h.tbl.of_frame (by rw [hr.rd, hr.wr]) hf (by simpa only [List.mem_singleton, forall_eq] using h.apart),
    h.apart⟩

theorem selectCand_ok {b T : Addr} {i a c j m : Nat} {s : State} (h : SelCtx b T i a s)
    (hi : i < 32) (hc : c < 3) (hj : j < 4) (hm : m < 8) :
    WP isa (.block (selectCand (96 * m + 32 * c + 8 * j) m)) s fun t =>
      t.gpr .r12 = s.gpr .r12 ||| (BitVec.ofNat 64 (combDw i m c j) &&& maskB (decide (a = m + 1))) ∧
      Rest [.r0, .r12] s t ∧ t.mem = s.mem := by
  have fit := h.tbl.fit
  obtain q_lt : 96 * i + 12 * m + 4 * c + j < 32 * 96 := by omega_using [hi, hc, hj, hm]
  obtain e : 768 * i + (96 * m + 32 * c + 8 * j) = 8 * (96 * i + 12 * m + 4 * c + j) := by omega_using []
  obtain ha : s.gpr .r16 + BitVec.ofNat 64 (96 * m + 32 * c + 8 * j) =
      T + BitVec.ofNat 64 (8 * (96 * i + 12 * m + 4 * c + j)) := by
    rw [h.r16, BitVec.add_assoc, ← BitVec.ofNat_add, e]
  obtain hv := h.tbl.words _ q_lt
  obtain lv : combWord (96 * i + 12 * m + 4 * c + j) = BitVec.ofNat 64 (combDw i m c j) := by
    unfold combWord; congr 2 <;> omega_arith
  obtain mm := h.masks m hm
  obtain hne : maskReg m ≠ .r0 := (maskReg_fact m hm).1
  unfold selectCand
  refine comb_ld (by decide) ⟨by omega_using [hc, hj, hm], by omega_using []⟩ ha
    (CallLay.inRegions_sub h.tbl.rd (by omega_using [hi, hc, hj, hm]) (by decide)) fun s₁ u₁ =>
    wp_and fun s₂ u₂ => comb_or fun s₃ u₃ => WP.block_nil ?_
  refine ⟨?_, (u₁.rest (by decide)).trans ((u₂.rest (by decide)).trans (u₃.rest (by decide))),
    by rw [u₃.mem, u₂.mem, u₁.mem]⟩
  rw [u₃.gpr, u₂.other .r12 (by decide), u₁.other .r12 (by decide), u₂.gpr, u₁.gpr, hv, lv,
    u₁.other _ hne, mm]

/-! ## Doublewords of the working space -/

/-- The doubleword at `P + d`, as a number. -/
def cdw (m : Mem) (P : Addr) (d : Nat) : Nat := (m.readW (P + BitVec.ofNat 64 d) 64).toNat

private theorem join_byte (x y : BitVec 32) {i : Nat} (hi : i < 8) :
    (x.setWidth 64 <<< 32 ||| y.setWidth 64).extractLsb' (8 * i) 8 =
      if i < 4 then y.extractLsb' (8 * i) 8 else x.extractLsb' (8 * (i - 4)) 8 := by
  ext j hj
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth]
  split
  · simp only [BitVec.getElem_extractLsb']
    simp (disch := omega_arith) [show 8 * i + j < 32 by omega_arith, show 8 * i + j < 64 by omega_using [hi, hj]]
  · simp only [BitVec.getElem_extractLsb']
    simp (disch := omega) [show ¬ 8 * i + j < 32 by omega_arith, show 8 * i + j < 64 by omega_using [hi, hj],
      show 8 * i + j - 32 = 8 * (i - 4) + j by omega_arith]
    intro; omega_using [hi, hj]

/-- A little-endian doubleword is its two words. -/
private theorem readW64_split (m : Mem) (a : Addr) :
    m.readW a 64 = (m.readW (a + BitVec.ofNat 64 4) 32).setWidth 64 <<< 32 |||
      (m.readW a 32).setWidth 64 := by
  show m.read a 8 = _
  refine Mem.read_eq_of_bytes fun i hi => ?_
  rw [join_byte _ _ hi]
  split
  · exact Mem.readW_byte m a ‹_›
  · rw [← Mem.readW_byte m _ (by omega_using [hi]), BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    congr 3; omega_arith

/-- A doubleword is its two words. -/
theorem cdw_split (m : Mem) (P : Addr) (d : Nat) : cdw m P d = wd m P d + 2 ^ 32 * wd m P (d + 4) := by
  unfold cdw wd
  rw [readW64_split, Offset.add_add]
  obtain h1 := (m.readW (P + BitVec.ofNat 64 d) 32).isLt
  obtain h2 := (m.readW (P + BitVec.ofNat 64 (d + 4)) 32).isLt
  generalize m.readW (P + BitVec.ofNat 64 d) 32 = lo at *
  generalize m.readW (P + BitVec.ofNat 64 (d + 4)) 32 = hi at *
  obtain e : (hi.setWidth 64 <<< 32 ||| lo.setWidth 64) = hi.setWidth 64 <<< 32 + lo.setWidth 64 := by
    rw [BitVec.add_eq_or_of_and_eq_zero]
    ext i hi'
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
      BitVec.getElem_zero]
    by_cases h : i < 32
    · simp [h]
    · simp [h, BitVec.getLsbD_of_ge lo i (by omega_using [h])]
  rw [e, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega_using [] : lo.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega_using [] : hi.toNat < 2 ^ 64),
    Nat.shiftLeft_eq]
  omega_using [h1, h2]

theorem cdw_write_self (m : Mem) (P : Addr) (d : Nat) (v : BitVec 64) :
    cdw (m.writeW (P + BitVec.ofNat 64 d) v) P d = v.toNat := by
  rw [cdw, Mem.readW_writeW_self64]

theorem cdw_write_other (m : Mem) (P : Addr) {d e : Nat} (v : BitVec 64) (h : d + 8 ≤ e ∨ e + 8 ≤ d)
    (hd : d + 8 ≤ 2 ^ 64) (he : e + 8 ≤ 2 ^ 64) :
    cdw (m.writeW (P + BitVec.ofNat 64 e) v) P d = cdw m P d := by
  rw [cdw, Mem.readW_writeW_sep (Offset.sep P h hd he) (by decide), cdw]

/-- Four doublewords, lowest first. -/
def cval4 (f : Nat → Nat) : Nat := f 0 + 2 ^ 64 * (f 1 + 2 ^ 64 * (f 2 + 2 ^ 64 * f 3))

theorem cval4_congr {f g : Nat → Nat} (h : ∀ i < 4, f i = g i) : cval4 f = cval4 g := by
  unfold cval4
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

/-- The number of an element is its four doublewords. -/
theorem V_eq4 (m : Mem) (P : Addr) (o : Nat) : V m P o = cval4 (fun j => cdw m P (o + 8 * j)) := by
  simp only [V, cval4, val32, limb, cdw_split]
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd]
  omega_arith

theorem val4_digits (v : Nat) :
    cval4 (fun j => v / 2 ^ (64 * j) % 2 ^ 64) = v % 2 ^ 256 := by
  simp only [cval4, Nat.mul_zero, Nat.mul_one, show 64 * 2 = 128 from rfl, show 64 * 3 = 192 from rfl,
    Nat.pow_zero, Nat.div_one]
  omega_using []

/-! ## The selection, continued -/

theorem selectDw_ok {b T : Addr} {i a c j : Nat} {s : State} (h : SelCtx b T i a s)
    (hi : i < 32) (hc : c < 3) (hj : j < 4) :
    WP isa (.block (selectDw c j)) s fun t =>
      Rest [.r0, .r12] s t ∧
      t.mem = s.mem.writeW (b + BitVec.ofNat 64 (64 + 32 * (4 + c) + 8 * j))
        (BitVec.ofNat 64 (selV i a c j)) := by
  unfold selectDw
  rw [WP.block_append_iff, WP.block_append_iff]
  -- The start: the identity's doubleword.
  obtain start : WP isa (.block (if c < 2 ∧ j = 0 then [.addi .r12 .r31 0] else [.li .r12 0])) s fun t =>
      t.gpr .r12 = BitVec.ofNat 64 (if a = 0 then idDw c j else 0) ∧ Rest [.r0, .r12] s t ∧
        t.mem = s.mem := by
    split
    · rename_i hcj
      refine wp_addi (by decide) (by decide) fun s₁ u₁ => WP.block_nil ⟨?_, u₁.rest (by decide), u₁.mem⟩
      rw [u₁.gpr, h.r31, BitVec.add_zero]
      by_cases a0 : a = 0 <;> simp [a0, hcj, idDw]
    · rename_i hcj
      refine wp_li (by decide) fun s₁ u₁ => WP.block_nil ⟨?_, u₁.rest (by decide), u₁.mem⟩
      rw [u₁.gpr, idDw, ite_eq_right hcj]
      split <;> rfl
  refine WP.mono start fun s₀ ⟨g₀, r₀, m₀⟩ => ?_
  -- The candidates.
  obtain h₀ := h.of_rest r₀ (by rw [m₀]; exact Frame.refl _ _)
  refine WP.mono (wp_range_flatMap (M := isa)
    (fun n t => SelCtx b T i a t ∧ Rest [.r0, .r12] s₀ t ∧ t.mem = s₀.mem ∧
      t.gpr .r12 = BitVec.ofNat 64 (if 1 ≤ a ∧ a ≤ n then combDw i (a - 1) c j else
        if a = 0 then idDw c j else 0))
    (fun n t hn ⟨ht, rt, mt, gt⟩ => ?_) 8 (Nat.le_refl _) s₀
    ⟨h₀, Rest.refl _ _, rfl, by rw [g₀, ite_eq_right (show ¬(1 ≤ a ∧ a ≤ 0) by omega_using [])]⟩) fun s₁ ⟨h₁, r₁, m₁, g₁⟩ => ?_
  · refine WP.mono (selectCand_ok ht hi hc hj hn) fun u ⟨gu, ru, mu⟩ =>
      ⟨ht.of_rest ru (by rw [mu]; exact Frame.refl _ _), rt.trans ru, mu.trans mt, ?_⟩
    rw [gu, gt, cand_fact a n]
    by_cases e : a = n + 1
    · subst e
      rw [ite_eq_left rfl, ite_eq_right (show ¬(1 ≤ n + 1 ∧ n + 1 ≤ n) by omega_using []),
        ite_eq_right (show ¬(n + 1 = 0) by omega_using []),
        ite_eq_left (show 1 ≤ n + 1 ∧ n + 1 ≤ n + 1 from ⟨by omega_using [], Nat.le_refl _⟩), Nat.add_sub_cancel]
      exact BitVec.zero_or
    · rw [ite_eq_right e]
      congr 1
      by_cases h1 : 1 ≤ a ∧ a ≤ n
      · rw [ite_eq_left h1, ite_eq_left (show 1 ≤ a ∧ a ≤ n + 1 from ⟨h1.1, by omega_using [h1]⟩)]
      · rw [ite_eq_right h1, ite_eq_right (show ¬(1 ≤ a ∧ a ≤ n + 1) by omega_using [e, h1])]
  -- The store.
  have hc₁ := h₁.ctx
  refine comb_std (a := b + BitVec.ofNat 64 (64 + 32 * (4 + c) + 8 * j)) (by decide) ⟨by omega_using [hc, hj], by omega_using []⟩
    (by rw [hc₁.r6]) (hc₁.inW (by omega_using [hc, hj])) fun t ut => WP.block_nil ⟨r₀.trans (r₁.trans (ut.rest _)), ?_⟩
  obtain sel : (if 1 ≤ a ∧ a ≤ 8 then combDw i (a - 1) c j else if a = 0 then idDw c j else 0) =
      selV i a c j := by
    unfold selV
    rcases Nat.eq_zero_or_pos a with a0 | apos
    · subst a0
      rw [ite_eq_right (show ¬(1 ≤ 0 ∧ 0 ≤ 8) by omega_using []), ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right (show ¬(a = 0) by omega_using [apos]), ite_eq_right (show ¬(a = 0) by omega_using [apos])]
      by_cases ha : a ≤ 8
      · rw [ite_eq_left ⟨apos, ha⟩, ite_eq_left ha]
      · rw [ite_eq_right (fun h => ha h.2), ite_eq_right ha]
  rw [ut.mem, m₁, m₀, g₁, sel]

/-- The slots 4–6 the selection writes. -/
abbrev selR (b : Addr) : Region := ⟨b + BitVec.ofNat 64 192, 96⟩

/-- The selection's invariant after `q` doublewords. -/
structure SelInv (b T : Addr) (i a : Nat) (s₀ : State) (q : Nat) (s : State) : Prop where
  sel : SelCtx b T i a s
  rest : Rest [.r0, .r12] s₀ s
  frame : Frame [selR b] s₀.mem s.mem
  dws : ∀ q' < q, cdw s.mem b (192 + 8 * q') = selV i a (q' / 4) (q' % 4)

theorem combSelect_ok {b T : Addr} {i a : Nat} {s : State} (h : SelCtx b T i a s) (hi : i < 32) :
    WP isa (.block combSelect) s fun t =>
      Rest [.r0, .r12] s t ∧ Frame [selR b] s.mem t.mem ∧
      ∀ q < 12, cdw t.mem b (192 + 8 * q) = selV i a (q / 4) (q % 4) := by
  unfold combSelect
  refine WP.mono (wp_range_flatMap (M := isa) (SelInv b T i a s) (fun q t hq h => ?_) 12
    (Nat.le_refl _) s ⟨h, Rest.refl _ _, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    fun t h => ⟨h.rest, h.frame, h.dws⟩
  obtain e : 64 + 32 * (4 + q / 4) + 8 * (q % 4) = 192 + 8 * q := by omega_using []
  refine WP.mono (selectDw_ok h.sel hi (by omega_using [hq]) (Nat.mod_lt _ (by decide))) fun u ⟨ru, mu⟩ => ?_
  rw [e] at mu
  obtain fw : Frame [selR b] t.mem u.mem := by
    rw [mu]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains b (by omega_using []) (by omega_using [hq]) (by omega_using []))
  refine ⟨h.sel.of_rest ru (fw.sub fun r hr => ⟨_, List.mem_singleton_self _, by
      rw [List.mem_singleton.mp hr]; exact Offset.sub_base b (by decide)⟩),
    h.rest.trans ru, h.frame.trans fw, fun q' hq' => ?_⟩
  rw [mu]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hq' with hq' | rfl
  · rw [cdw_write_other _ _ _ (by omega_using [hq']) (by omega_arith) (by omega_using [hq])]
    exact h.dws q' hq'
  · rw [cdw_write_self, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (selV_lt i a _ _)]

/-! ## The slots -/

/-- The selected entry's coordinate `c` in slot `4 + c`. -/
theorem sel_env {m : Mem} {b : Addr} {i a : Nat} (ha : a ≤ 8)
    (h : ∀ q < 12, cdw m b (192 + 8 * q) = selV i a (q / 4) (q % 4))
    (sl : Slot) (c : Nat) (hc : c < 3) (hs : sl.val = 4 + c) :
    env m b sl = combCoord (combCached i a) c := by
  obtain hv : V m b (offset sl) = (combCoord (combCached i a) c).val := by
    rw [V_eq4]
    obtain hl : ∀ j < 4, cdw m b (offset sl + 8 * j) =
        (combCoord (combCached i a) c).val / 2 ^ (64 * j) % 2 ^ 64 := fun j hj => by
      obtain e := h (4 * c + j) (by omega_using [hc, hj])
      rw [selV_eq ha (by omega_using [hc, hj]) (by omega_using [hj])] at e
      rw [show (4 * c + j) / 4 = c by omega_using [hj], show (4 * c + j) % 4 = j by omega_using [hj],
        show 192 + 8 * (4 * c + j) = offset sl + 8 * j by simp only [offset, hs]; omega_using []] at e
      exact e
    rw [cval4_congr hl, val4_digits,
      Nat.mod_eq_of_lt (Nat.lt_trans (combCoord (combCached i a) c).isLt (by decide))]
  simp only [env, FS, hv, VG.Proof.X25519.toFe_self]



/-! ## The addition -/

/-- What `addAffineOps` computes, from the point's coordinates and the cached entry's. -/
def mixedResult (x y z t q₀ q₁ q₂ : Spec.X25519.Fe) : Spec.Ed25519.Point :=
  let a := (y - x) * q₀
  let b := (y + x) * q₁
  let c := t * q₂
  let dd := z + z
  ⟨(b - a) * (dd - c), (dd + c) * (b + a), (dd - c) * (dd + c), (b - a) * (b + a)⟩

theorem mixedResult_eq (p q : Spec.Ed25519.Point) (hz : q.Z = 1) :
    mixedResult p.X p.Y p.Z p.T (q.Y - q.X) (q.Y + q.X) (q.T * 2 * Spec.Ed25519.d) =
      Spec.Ed25519.pointAdd p q := by
  simp only [mixedResult, Spec.Ed25519.pointAdd, hz]
  -- `-lia`: Lean 4.36's `grind` builds a proof the kernel rejects from `lia`
  -- over `Fin` of a non-literal modulus (lean4#15857, fixed in 4.37).
  congr 1 <;> grind -lia

theorem addAffineOps_formula (e : Env) :
    point (evalOps addAffineOps e) 0 1 2 3 = mixedResult (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) :=
  rfl

/-! ## The step -/

theorem maskB_eq (b : Bool) : maskB b = 0 - BitVec.ofNat 64 b.toNat := by cases b <;> decide

theorem magOf_eq (n : Nat) : magOf n = Proof.Ed25519.mag n := rfl

/-- Nibble `i` of a little-endian number is that of byte `i / 2` of its bytes. -/
theorem nib_decodeLE (bs : List Byte) (i : Nat) :
    Proof.Ed25519.nib (Spec.Ed25519.decodeLE bs) i = (bs.getD (i / 2) 0).toNat / 16 ^ (i % 2) % 16 := by
  obtain hb := Proof.Ed25519.decodeLE_byte bs (i / 2)
  obtain e16 : 16 ^ i = 256 ^ (i / 2) * 16 ^ (i % 2) := by
    conv_lhs => rw [← Nat.div_add_mod i 2, pow_add, pow_mul]
    rfl
  rw [Proof.Ed25519.nib, e16, ← Nat.div_div_eq_div_mul]
  generalize Spec.Ed25519.decodeLE bs / 256 ^ (i / 2) = y at hb
  generalize (bs.getD (i / 2) 0).toNat = b at hb ⊢
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [h, pow_zero, Nat.div_one, Nat.div_one]; omega_using [hb]
  · rw [h, pow_one]; omega_using [hb]

/-- Nibble `i` of the scalar's bytes is the decoded scalar's. -/
theorem nibAt_eq (m : Mem) (p : Addr) {i : Nat} (hi : i < 64) :
    nibAt m p i = Proof.Ed25519.nib (Spec.Ed25519.decodeLE (Spec.Ed25519.bytesAt m p 32)) i := by
  obtain hg : (Spec.Ed25519.bytesAt m p 32).getD (i / 2) 0 = m (p + BitVec.ofNat 64 (i / 2)) := by
    simp [Spec.Ed25519.bytesAt, List.getD_eq_getElem?_getD, show i / 2 < 32 by omega_using [hi]]
  rw [nib_decodeLE, hg, nibAt]


/-- The second half of the addition's operations are inlined. -/
theorem fieldOp_code {op : FieldOp} (h : op.inline = true) : op.code = .block op.instrs := by
  cases op <;> first | rfl | simp [FieldOp.inline] at h

/-- Inline operations run as one block. -/
theorem fieldCode_flat : ∀ (ops : List FieldOp), (∀ op ∈ ops, op.inline = true) → ∀ {s : State} {Q : State → Prop},
    WP isa (fieldCode ops) s Q → WP isa (.block (ops.flatMap FieldOp.instrs)) s Q
  | [], _, _, _, h => h
  | op :: ops, hi, s, Q, h => by
    rw [List.flatMap_cons, WP.block_append_iff]
    rw [fieldCode, WP.seq_iff, fieldOp_code (hi op List.mem_cons_self)] at h
    exact WP.mono h fun t ht => fieldCode_flat ops (fun o ho => hi o (List.mem_cons_of_mem _ ho)) ht

theorem addParts : addPart1 ++ addPart2 = addAffineOps := rfl

/-- The table is apart from the working space's first 1024 bytes, as the woven step needs. -/
theorem tabApart_of {s : State} {b T : Addr} {i : Nat} (hi : i < 32) (h6 : s.gpr .r6 = b)
    (h16 : s.gpr .r16 = T + BitVec.ofNat 64 (768 * i)) (apart : (TBL T).Disjoint ⟨b, 8192⟩) :
    Interleave.TabApart .r6 .r16 1024 768 s := by
  intro o ho o' ho' e
  rw [h6, h16, BitVec.add_assoc, ← BitVec.ofNat_add] at e
  exact apart _ (Offset.contains_base T (n := 1) (by omega_using [hi, ho']) (by omega_using [hi, ho']))
    (e ▸ Offset.contains_base b (n := 1) (by omega_using [ho]) (by omega_using [ho]))

/-- The second half of the addition and the selection are independent. -/
theorem addSelect_indep : (((Interleave.footprints .r6 .r16 1024 768).blockFp (addPart2.flatMap FieldOp.instrs)).bind
    fun A => ((Interleave.footprints .r6 .r16 1024 768).blockFp combSelect).map fun B => Interleave.Fp.indep A B) =
    some true := by
  lit_decide

/-! ## The doublings -/

theorem State.callEntry_rest (s : State) : Rest fclob s s.callEntry :=
  ⟨fun r hr => State.callEntry_gpr _ (by revert hr; cases r <;> decide), rfl, rfl, rfl⟩

theorem dblOps_lrSafe : lrSafe (fieldCode dblOpsXYZ) = true := by decide

/-- After `4 - n` of the loop's doublings from `p`, with `n` left (`r19`). -/
structure CDblInv (b : Addr) (s0 : State) (p : Spec.Ed25519.Point) (n : Nat) (t : State) : Prop where
  lo : 1 ≤ n
  hi : n ≤ 4
  ctx : Ctx8 b t
  r19 : t.gpr .r19 = BitVec.ofNat 64 n
  rest : Rest (.r19 :: fclob) s0 t
  frame : Frame [FA b] s0.mem t.mem
  keep : ∀ i : Slot, (4 ≤ i.val ∧ i.val < 8 ∨ 15 ≤ i.val) → env t.mem b i = env s0.mem b i
  pt : ∃ T, point (env t.mem b) 0 1 2 3 = { dblN p (4 - n) with T := T }
  et : n < 4 → env t.mem b 11 * env t.mem b 14 = (dblN p (4 - n)).T

/-- After the loop: four doublings but `T`, and `EH`. -/
structure CDblPost (b : Addr) (s0 : State) (p : Spec.Ed25519.Point) (t : State) : Prop where
  ctx : Ctx8 b t
  rest : Rest (.r19 :: fclob) s0 t
  frame : Frame [FA b] s0.mem t.mem
  keep : ∀ i : Slot, (4 ≤ i.val ∧ i.val < 8 ∨ 15 ≤ i.val) → env t.mem b i = env s0.mem b i
  pt : ∃ T, point (env t.mem b) 0 1 2 3 = { dblN p 4 with T := T }
  et : env t.mem b 11 * env t.mem b 14 = (dblN p 4).T

private theorem sub_one_fact : ∀ n < 5, 1 ≤ n → BitVec.ofNat 64 n - BitVec.ofNat 64 1 = BitVec.ofNat 64 (n - 1) ∧
    (BitVec.ofNat 64 (n - 1) != 0) = decide (n - 1 ≠ 0) := by decide

theorem combDblLoop_ok {b : Addr} {s0 : State} {p : Spec.Ed25519.Point} {n : Nat} {t : State}
    (h : CDblInv b s0 p n t) :
    WP isa (.loop (.seq (.call "vg_ed25519_comb_double" (fieldCode dblOpsXYZ)) (.block [.subi .r19 .r19 1]))
      (.nonzero .d .r19)) t (CDblPost b s0 p) := by
  refine WP.loop (M := isa) (CDblInv b s0 p) (fun n t h => ?_) n t h
  obtain hce : Ctx8 b t.callEntry :=
    ⟨by rw [State.callEntry_gpr _ (by decide), h.ctx.r6], by rw [State.callEntry_wr]; exact h.ctx.wr⟩
  refine WP.seq (WP.callOf (WP.keepLr dblOps_lrSafe (WP.mono (fieldCode_ok _ hce.ctx) fun v ⟨kv, ev⟩ => ?_)))
  refine wp_subi (imm := 1) (by decide) (by decide) fun u uu => WP.block_nil ?_
  obtain ⟨T, pt⟩ := h.pt
  have hn := h.lo
  have hn4 := h.hi
  obtain sf := sub_one_fact n (by omega_using [hn4]) hn
  obtain hk : 4 - (n - 1) = 4 - n + 1 := by omega_using [hn, hn4]
  obtain emem : env t.callEntry.mem b = env t.mem b := rfl
  obtain pv : point (env u.mem b) 0 1 2 3 = { dblN p (4 - (n - 1)) with T := env t.mem b 3 } := by
    rw [uu.mem, ev, emem, dblOpsXYZ_eval, pt, dblPoint_T, hk]; rfl
  obtain ev' : env u.mem b 11 * env u.mem b 14 = (dblN p (4 - (n - 1))).T := by
    rw [uu.mem, ev, emem, dblOpsXYZ_ET, pt, dblPoint_T, hk]; rfl
  obtain e19 : u.gpr .r19 = BitVec.ofNat 64 (n - 1) := by
    rw [uu.gpr, kv.rest.gpr _ (by decide), State.callEntry_gpr _ (by decide), h.r19, sf.1]
  obtain ru : Rest (.r19 :: fclob) s0 u :=
    h.rest.trans (((State.callEntry_rest t).mono (by decide)).trans ((kv.rest.mono (by decide)).trans
      (uu.rest (by decide))))
  obtain hcu : Ctx8 b u := h.ctx.of_rest (((State.callEntry_rest t).mono (ws' := .r19 :: fclob) (by decide)).trans
    ((kv.rest.mono (by decide)).trans (uu.rest (by decide)))) (by decide)
  obtain fu : Frame [FA b] s0.mem u.mem := by rw [uu.mem]; exact h.frame.trans kv.frame
  obtain ku : ∀ i : Slot, (4 ≤ i.val ∧ i.val < 8 ∨ 15 ≤ i.val) → env u.mem b i = env s0.mem b i := fun i hi => by
    rw [uu.mem, ev, emem, dblOpsXYZ_keep _ i hi, h.keep i hi]
  rw [eval_nonzero, e19, sf.2]
  by_cases h1 : n = 1
  · subst h1
    exact .inl ⟨by simp, hcu, ru, fu, ku, ⟨_, pv⟩, ev'⟩
  · exact .inr ⟨by rw [decide_eq_true (by omega_using [hn, h1] : n - 1 ≠ 0)], n - 1, by omega_using [hn], by omega_using [hn, h1],
      by omega_using [hn4], hcu, e19, ru, fu, ku, ⟨_, pv⟩, fun _ => ev'⟩

/-- **Four doublings**, by the loop of calls and `T = EH`. -/
theorem combDbls_ok {b : Addr} {s : State} (hc : Ctx8 b s) :
    WP isa (combDbls 4) s fun t => Rest (.r19 :: fclob) s t ∧ Frame [FA b] s.mem t.mem ∧
      point (env t.mem b) 0 1 2 3 = dblN (point (env s.mem b) 0 1 2 3) 4 ∧
      ∀ i : Slot, (4 ≤ i.val ∧ i.val < 8 ∨ 15 ≤ i.val) → env t.mem b i = env s.mem b i := by
  unfold combDbls
  refine WP.seq (wp_li (by decide) fun s1 u1 => WP.block_nil ?_)
  obtain hc1 : Ctx8 b s1 := hc.of_rest (u1.rest (ws := [.r19]) (by decide)) (by decide)
  refine WP.seq (WP.mono (combDblLoop_ok (s0 := s) (p := point (env s.mem b) 0 1 2 3) (n := 4)
    ⟨by decide, le_rfl, hc1, u1.gpr, u1.rest (by decide), by rw [u1.mem]; exact Frame.refl _ _,
      fun i _ => by rw [u1.mem],
      ⟨(point (env s.mem b) 0 1 2 3).T, by rw [u1.mem]; rfl⟩, fun h => absurd h (by decide)⟩) fun v hv => ?_)
  obtain ⟨T, pt⟩ := hv.pt
  refine WP.mono (fieldCode_ok _ hv.ctx.ctx) fun t ⟨kt, et⟩ =>
    ⟨hv.rest.trans (kt.rest.mono (by decide)), hv.frame.trans kt.frame, ?_, fun i hi => ?_⟩
  · rw [et, mulT_eval _ pt hv.et]
  · rw [et, ← hv.keep i hi]
    exact Fun.update_of_ne (fun e => by subst e; revert hi; decide) _ _

/-- The sign's mask in the working space. -/
abbrev SGNR (b : Addr) : Region := ⟨b + BitVec.ofNat 64 SGN, 8⟩

/-- What a step writes: the sign's mask and the field area. -/
abbrev stepW (b : Addr) : List Region := [SGNR b, FA b]

/-- The registers the comb writes. -/
abbrev combR : List Reg := .r15 :: .r16 :: .r31 :: maskRegs ++ fclob

theorem stepW_ws {b : Addr} {m m' : Mem} (hf : Frame (stepW b) m m') : Frame [⟨b, 8192⟩] m m' :=
  hf.sub fun r hr => ⟨_, List.mem_singleton_self _, by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact Offset.sub_base _ (by decide)⟩

/-- The bytes from `1024` are apart from what a step writes. -/
theorem byte_apart {b : Addr} {m m' : Mem} (hf : Frame (stepW b) m m') {d : Nat} (h1 : 1024 ≤ d) (h2 : d < 8192) :
    byteAt m' b d = byteAt m b d := by
  unfold byteAt
  refine congrArg _ (hf _ fun r hr => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact fun hc => Offset.disjoint b (d := d) (n := 1) (e := SGN) (k := 8) (.inr (by
      simp only [SGN]; omega_using [h1])) (by omega_using [h2]) (by decide) _ (Region.contains_self _ _) hc
  · exact fun hc => Offset.disjoint b (d := d) (n := 1) (e := 64) (k := 960) (.inr (by
      omega_using [h1])) (by omega_using [h2]) (by decide) _ (Region.contains_self _ _) hc

/-- The scalar's nibbles are apart from what a step writes. -/
theorem scal_apart {b : Addr} {m m' : Mem} (hf : Frame (stepW b) m m') {i : Nat} (hi : i < 64) :
    nibC m' b i = nibC m b i :=
  byte_apart hf (by simp only [SCAL]; omega_using []) (by simp only [SCAL]; omega_using [hi])

/-- The region `[d, d + n)` of the working space is apart from slot `sl` unless they meet. -/
theorem slot_apart {b : Addr} (sl : Slot) {d n : Nat} (h : d + n ≤ offset sl ∨ offset sl + 32 ≤ d)
    (hn : d + n ≤ 8192) :
    (⟨b + BitVec.ofNat 64 (offset sl), 32⟩ : Region).Disjoint ⟨b + BitVec.ofNat 64 d, n⟩ :=
  Offset.disjoint _ (by omega_using [h]) (by simp only [offset]; have := sl.isLt; omega_using []) (by omega_using [hn])

/-! ## The accumulator -/

/-- The scalar of the start, `combStart = [combA]B`: `16 combA ≡ 17 G` modulo the group's order. -/
def combA : Nat := 241233519244408740465772885434766474680441309164731664980943997787710529170

/-- The accumulator's multiple of `B` after `n` steps (and the doublings after step 31). -/
def accV (S n : Nat) : ℤ :=
  if n < 32 then (combA : ℤ) + Proof.Ed25519.oddSumZ S n
  else 16 * ((combA : ℤ) + Proof.Ed25519.oddSumZ S 32) + Proof.Ed25519.evenSumZ S (n - 32)

theorem accV_step {S j : Nat} (h1 : 1 ≤ j) (h64 : j ≤ 64) (h32 : j ≠ 32) :
    accV S j = accV S (j - 1) + Proof.Ed25519.sdig S (sIdx (j - 1)) * 256 ^ ((j - 1) % 32) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega_using [h1]⟩
  rw [Nat.add_sub_cancel]
  by_cases hk : k < 31
  · rw [accV, ite_eq_left (by omega_using [hk]), accV, ite_eq_left (by omega_using [hk]),
      show sIdx k = 2 * k + 1 by simp only [sIdx]; omega_using [hk], Nat.mod_eq_of_lt (by omega_using [hk])]
    simp only [Proof.Ed25519.oddSumZ]
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 32 := ⟨k - 32, by omega_using [hk, h32]⟩
    rw [accV, ite_eq_right (by omega_using []), accV, ite_eq_right (by omega_using []),
      show m + 32 + 1 - 32 = m + 1 by omega_using [], show m + 32 - 32 = m by omega_using [],
      show sIdx (m + 32) = 2 * m by simp only [sIdx]; omega_using [h64],
      show (m + 32) % 32 = m by omega_using [h64]]
    simp only [Proof.Ed25519.evenSumZ]
    ring

theorem accV_32 (S : Nat) : accV S 32 = 16 * (accV S 31 + Proof.Ed25519.sdig S (sIdx 31) * 256 ^ 31) := by
  simp only [accV, show ¬(32 < 32) by decide, show 31 < 32 by decide, ↓reduceIte, Nat.sub_self,
    Proof.Ed25519.evenSumZ, show sIdx 31 = 2 * 31 + 1 by decide]
  rw [show (32 : Nat) = 31 + 1 from rfl, Proof.Ed25519.oddSumZ]
  ring

/-- The entry of step `k < 64`, negated for a negative digit, represents its digit's multiple. -/
theorem stepEntry_ok (S k : Nat) :
    ∃ q, (if Proof.Ed25519.nib S (sIdx k) < 8 then Proof.Ed25519.negCached (combCached (k % 32)
        (Proof.Ed25519.mag (Proof.Ed25519.nib S (sIdx k))))
      else combCached (k % 32) (Proof.Ed25519.mag (Proof.Ed25519.nib S (sIdx k)))) = Proof.Ed25519.cache q ∧
      q.Z = 1 ∧ Rep q ((Proof.Ed25519.sdig S (sIdx k) * 256 ^ (k % 32)) • baseAff) := by
  obtain ⟨q, h1, h2, h3⟩ := Proof.Ed25519.combEntry_ok (k % 32) _ (Nat.mod_lt _ (by decide)) (Proof.Ed25519.nib_lt S (sIdx k))
  exact ⟨q, h1, h2, by simpa only [Proof.Ed25519.sdig] using h3⟩

/-! ## The negation -/

theorem combNeg_ok {b : Addr} {s : State} (hc : Ctx8 b s) {i n : Nat}
    (sgn : s.mem.readW (b + BitVec.ofNat 64 SGN) 64 = maskB (decide (n < 8)))
    (ent : ∀ c < 3, ∀ sl : Slot, sl.val = 4 + c → env s.mem b sl = combCoord (combCached i (magOf n)) c)
    (e21 : env s.mem b 21 = 0) {q : Spec.Ed25519.Point}
    (hq : (if n < 8 then Proof.Ed25519.negCached (combCached i (Proof.Ed25519.mag n))
      else combCached i (Proof.Ed25519.mag n)) = Proof.Ed25519.cache q) :
    WP isa combNeg s fun t => Rest fclob s t ∧ Frame [FA b] s.mem t.mem ∧
      env t.mem b 4 = q.Y - q.X ∧ env t.mem b 5 = q.Y + q.X ∧ env t.mem b 6 = q.T * 2 * Spec.Ed25519.d ∧
      ∀ i : Slot, (i.val < 4 ∨ 8 ≤ i.val) → env t.mem b i = env s.mem b i := by
  rw [combNeg, WP.seq_iff]
  refine WP.mono (fieldCode_ok [.sub 7 21 6] hc.ctx) fun w ⟨kw, ew⟩ => ?_
  obtain cw := hc.of_keep kw
  rw [List.singleton_append]
  obtain sgnw : w.mem.readW (b + BitVec.ofNat 64 SGN) 64 = maskB (decide (n < 8)) := by
    rw [kw.frame.readW (r := SGNR b) (Region.contains_self _ _)
      (by simp only [List.mem_singleton, forall_eq]; exact Offset.disjoint _ (by decide) (by decide) (by decide))
      (by decide), sgn]
  refine comb_ld (a := b + BitVec.ofNat 64 SGN) (by decide) ⟨by decide, by decide⟩ (by rw [cw.r6])
    (cw.inR (by decide)) fun x₀ ux => ?_
  let sw := (decide (n < 8)).toNat
  obtain hsw : sw ≤ 1 := Bool.toNat_le _
  obtain cx₀ := cw.of_rest (ux.rest (ws := [.r11]) (by decide)) (by decide)
  obtain t0x : x₀.gpr .r11 = 0 - BitVec.ofNat 64 sw := by rw [ux.gpr, sgnw, maskB_eq]
  refine WP.append (cswapSlot_ok cx₀ hsw t0x 4 5 (by decide)) fun x₁ ⟨r₁, f₁, a₁, c₁, k₁⟩ => ?_
  refine WP.mono (cswapSlot_ok (cx₀.of_rest r₁ (by decide)) hsw (by rw [r₁.gpr _ (by decide), t0x]) 6 7 (by decide))
    fun x ⟨r₂, f₂, a₂, c₂, k₂⟩ => ?_
  obtain e4 := ent 0 (by decide) 4 rfl
  obtain e5 := ent 1 (by decide) 5 rfl
  obtain e6 := ent 2 (by decide) 6 rfl
  obtain w4 : env w.mem b 4 = env s.mem b 4 := by rw [ew]; rfl
  obtain w5 : env w.mem b 5 = env s.mem b 5 := by rw [ew]; rfl
  obtain w6 : env w.mem b 6 = env s.mem b 6 := by rw [ew]; rfl
  obtain w7 : env w.mem b 7 = env s.mem b 21 - env s.mem b 6 := by rw [ew]; rfl
  obtain wlow : ∀ i : Slot, i ≠ 7 → env w.mem b i = env s.mem b i := fun i hi => by
    rw [ew]; exact Fun.update_of_ne hi _ _
  obtain ex₀ : env x₀.mem b = env w.mem b := by rw [ux.mem]
  obtain x4 : env x.mem b 4 = sel sw (env w.mem b 4) (env w.mem b 5) := by
    rw [k₂ 4 (by decide) (by decide), a₁, ex₀]
  obtain x5 : env x.mem b 5 = sel sw (env w.mem b 5) (env w.mem b 4) := by
    rw [k₂ 5 (by decide) (by decide), c₁, ex₀]
  obtain x6 : env x.mem b 6 = sel sw (env w.mem b 6) (env w.mem b 7) := by
    rw [a₂, k₁ 6 (by decide) (by decide), k₁ 7 (by decide) (by decide), ex₀]
  obtain cq : env x.mem b 4 = q.Y - q.X ∧ env x.mem b 5 = q.Y + q.X ∧
      env x.mem b 6 = q.T * 2 * Spec.Ed25519.d := by
    obtain c0 : ∀ p, combCoord p 0 = p.X := fun _ => rfl
    obtain c1 : ∀ p, combCoord p 1 = p.Y := fun _ => rfl
    obtain c2 : ∀ p, combCoord p 2 = p.Z := fun _ => rfl
    rw [c0, magOf_eq] at e4
    rw [c1, magOf_eq] at e5
    rw [c2, magOf_eq] at e6
    rw [x4, x5, x6, w4, w5, w6, w7, e4, e5, e6, e21]
    obtain hc := congrArg (fun p => (p.X, p.Y, p.Z)) hq
    simp only [Proof.Ed25519.cache, Prod.mk.injEq] at hc
    by_cases hlt : n < 8
    · have : sw = 1 := by simp only [sw, hlt, decide_true, Bool.toNat_true]
      simp only [hlt, ↓reduceIte, Proof.Ed25519.negCached] at hc
      simp only [sel, this, ↓reduceIte]
      exact hc
    · have : sw = 0 := by simp only [sw, hlt, decide_false, Bool.toNat_false]
      simp only [hlt, ↓reduceIte] at hc
      simp only [sel, this, show (0 : Nat) ≠ 1 from by decide, ↓reduceIte]
      exact hc
  refine ⟨(kw.rest.mono (by decide)).trans ((ux.rest (by decide)).trans ((r₁.mono (by decide)).trans
      (r₂.mono (by decide)))), ?_, cq.1, cq.2.1, cq.2.2, fun i hi => ?_⟩
  · have f₁' := f₁
    rw [ux.mem] at f₁'
    exact kw.frame.trans (f₁'.trans f₂)
  · rw [k₂ i (fun e => by subst e; simp at hi) (fun e => by subst e; simp at hi),
      k₁ i (fun e => by subst e; simp at hi) (fun e => by subst e; simp at hi), ex₀,
      wlow i (fun e => by subst e; simp at hi)]

/-! ## The step -/

/-- What the loop never changes: the tables, apart from the working space. -/
structure CombEnv (s₀ : State) (b T : Addr) : Prop where
  tbl : TblAt s₀ T
  apart : (TBL T).Disjoint ⟨b, 8192⟩

theorem tbl_stepW {b T : Addr} (apart : (TBL T).Disjoint ⟨b, 8192⟩) : ∀ r ∈ stepW b, (TBL T).Disjoint r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> exact apart.sub_right (Offset.sub_base _ (by decide))

private theorem maskReg_fclob : ∀ k < 8, maskReg k ∉ fclob := by decide

theorem SelCtx.of_keep {b T : Addr} {i a : Nat} {s t : State} (h : SelCtx b T i a s) (k : Keep b s t) :
    SelCtx b T i a t :=
  ⟨h.ctx.of_keep k, (k.rest.gpr _ (by decide)).trans h.r16,
    fun m hm => (k.rest.gpr _ (maskReg_fclob m hm)).trans (h.masks m hm), (k.rest.gpr _ (by decide)).trans h.r31,
    h.tbl.of_frame (by rw [k.rest.rd, k.rest.wr]) k.frame (by
      simp only [List.mem_singleton, forall_eq]; exact h.apart.sub_right (Offset.sub_base _ (by decide))),
    h.apart⟩

/-- The loop's invariant, before step `j` (which adds the entry of step `j - 1`). -/
structure CombInv (s₀ : State) (b T : Addr) (S : Nat) (j : Nat) (s : State) : Prop where
  lo : 1 ≤ j
  hi : j ≤ 65
  ctx : Ctx8 b s
  r15 : s.gpr .r15 = BitVec.ofNat 64 j
  r16 : s.gpr .r16 = T + BitVec.ofNat 64 (768 * (j % 32))
  sym : s.syms combSym = T
  zero : env s.mem b 21 = 0
  acc : Rep (point (env s.mem b) 0 1 2 3) (accV S (j - 1) • baseAff)
  ent : j ≤ 64 → ∀ c < 3, ∀ sl : Slot, sl.val = 4 + c →
    env s.mem b sl = combCoord (combCached ((j - 1) % 32) (magOf (Proof.Ed25519.nib S (sIdx (j - 1))))) c
  sgn : j ≤ 64 →
    s.mem.readW (b + BitVec.ofNat 64 SGN) 64 = maskB (decide (Proof.Ed25519.nib S (sIdx (j - 1)) < 8))
  rest : Rest combR s₀ s
  frame : Frame (stepW b) s₀.mem s.mem
  scalar : ∀ i < 64, nibC s.mem b i = Proof.Ed25519.nib S i

private theorem counter_fact : ∀ j ≤ 64,
    BitVec.ofNat 64 j + BitVec.ofNat 64 1 = BitVec.ofNat 64 (j + 1) ∧
    (BitVec.ofNat 64 (j + 1) &&& BitVec.ofNat 64 31) * BitVec.ofNat 64 768 = BitVec.ofNat 64 (768 * ((j + 1) % 32)) ∧
    ((BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 33) == 0) = decide (j = 32) ∧
    ((BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 65) != 0) = decide (j + 1 ≠ 65) := by decide +kernel

theorem magOf_le8 {n : Nat} (hn : n < 16) : magOf n ≤ 8 := by unfold magOf; split <;> omega_arith

/-- The selected entry's slots, and the others, after the selection. -/
theorem sel_slots {b : Addr} {z y : State} (fy : Frame [selR b] z.mem y.mem) :
    ∀ sl : Slot, (sl.val < 4 ∨ 7 ≤ sl.val) → env y.mem b sl = env z.mem b sl := fun sl hs =>
  env_keep fy sl fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact slot_apart sl (by simp only [offset]; have := sl.isLt; omega_using [hs]) (by decide)

theorem combStep_ok {s₀ s : State} {b T : Addr} {S j : Nat} (E : CombEnv s₀ b T)
    (h : CombInv s₀ b T S j s) (hj : j ≤ 64) :
    WP isa combStep s fun t => isa.eval (.nonzero .d .r7) t = some (decide (j + 1 ≠ 65)) ∧
      CombInv s₀ b T S (j + 1) t := by
  obtain h1 := h.lo
  obtain cf := counter_fact j hj
  obtain hrr : s.rd ++ s.wr = s₀.rd ++ s₀.wr := by rw [h.rest.rd, h.rest.wr]
  obtain hT : TblAt s T := E.tbl.of_frame hrr (stepW_ws h.frame)
    (by simpa only [List.mem_singleton, forall_eq] using E.apart)
  obtain hk : j - 1 < 64 := by omega_using [h1, hj]
  obtain ⟨q, hq, hqz, hrq⟩ := stepEntry_ok S (j - 1)
  rw [combStep]
  -- The negation of the entry of step `j - 1`.
  refine WP.seq (WP.mono_syms (combNeg_ok h.ctx (h.sgn hj) (h.ent hj) h.zero hq)
    fun w ⟨rw', fw, w4, w5, w6, wk⟩ syw => ?_)
  obtain cw : Ctx8 b w := h.ctx.of_rest rw' (by decide)
  -- The digit of step `j`.
  refine WP.seq (WP.mono_syms (combDigit_ok cw hj (by rw [rw'.gpr _ (by decide), h.r15]))
    fun u ⟨ru, mu, gm, g31⟩ syu => ?_)
  obtain ⟨d1, d2⟩ := dIdx_le hj
  obtain xw : byteAt w.mem b (dIdx j) = byteAt s.mem b (dIdx j) :=
    byte_apart (fw.mono (by simp)) (by omega_using [d1]) (by omega_using [d2])
  rw [xw] at mu gm g31
  obtain fu : Frame [SGNR b] w.mem u.mem := by
    rw [mu]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  obtain cu := cw.of_rest ru (by decide)
  -- The first half of the addition.
  refine WP.seq (WP.mono_syms (fieldCode_ok addPart1 cu.ctx) fun v ⟨kv, ev⟩ syv => ?_)
  obtain cv := cu.of_keep kv
  obtain fv : Frame (stepW b) s.mem v.mem :=
    (fw.mono (by simp)).trans ((fu.mono (by simp)).trans (kv.frame.mono (by simp)))
  obtain hTv : TblAt v T := hT.of_frame (by rw [kv.rest.rd, kv.rest.wr, ru.rd, ru.wr, rw'.rd, rw'.wr]) fv
    (tbl_stepW E.apart)
  obtain hsel : SelCtx b T (j % 32) (magOf (byteAt s.mem b (dIdx j))) v :=
    ⟨cv, by rw [kv.rest.gpr _ (by decide), ru.gpr _ (by decide), rw'.gpr _ (by decide), h.r16],
      fun m hm => by rw [kv.rest.gpr _ (maskReg_fclob m hm)]; exact gm m hm,
      by rw [kv.rest.gpr _ (by decide)]; exact g31, hTv, E.apart⟩
  -- The second half of the addition, woven with the selection of the entry of step `j`.
  obtain woven : WP isa (.block addSelect) v fun y =>
      ∃ z, Keep b v z ∧ env z.mem b = evalOps addPart2 (env v.mem b) ∧ Rest [.r0, .r12] z y ∧
        Frame [selR b] z.mem y.mem ∧
        ∀ q < 12, cdw y.mem b (192 + 8 * q) = selV (j % 32) (magOf (byteAt s.mem b (dIdx j))) (q / 4) (q % 4) := by
    unfold addSelect
    refine Interleave.weave_tab addSelect_indep (tabApart_of (Nat.mod_lt _ (by decide)) cv.r6 hsel.r16 E.apart) ?_
    refine fieldCode_flat addPart2 (by decide) (WP.mono (fieldCode_ok addPart2 cv.ctx) fun z ⟨kz, ez⟩ => ?_)
    exact WP.mono (combSelect_ok (hsel.of_keep kz) (Nat.mod_lt _ (by decide))) fun y ⟨ry, fy, ly⟩ =>
      ⟨z, kz, ez, ry, fy, ly⟩
  refine WP.seq (WP.mono_syms woven fun y ⟨z, kz, ez, ry, fy, ly⟩ syy => ?_)
  obtain cz : Ctx8 b z := cv.of_keep kz
  obtain cy : Ctx8 b y := cz.of_rest ry (by decide)
  obtain fsel : Frame [FA b] z.mem y.mem :=
    fy.sub fun r hr => ⟨FA b, List.mem_singleton_self _, by
      rw [List.mem_singleton.mp hr]; exact Offset.sub _ (by decide) (by decide)⟩
  obtain fy' : Frame (stepW b) s.mem y.mem := fv.trans ((kz.frame.mono (by simp)).trans (fsel.mono (by simp)))
  obtain eu : env u.mem b = env w.mem b := funext fun sl => env_keep fu sl fun r hr => by
    rw [List.mem_singleton.mp hr]; exact slot_apart sl (by simp only [offset, SGN]; omega_using []) (by decide)
  obtain ey : ∀ sl : Slot, (sl.val < 4 ∨ 7 ≤ sl.val) →
      env y.mem b sl = evalOps addAffineOps (env w.mem b) sl := fun sl hs => by
    rw [sel_slots fy sl hs, ez, ev, eu, ← addParts]
    simp only [evalOps, List.foldl_append]
  -- The accumulator after the addition.
  obtain acc' : Rep (point (env y.mem b) 0 1 2 3)
      ((accV S (j - 1) + Proof.Ed25519.sdig S (sIdx (j - 1)) * 256 ^ ((j - 1) % 32)) • baseAff) := by
    obtain e := mixedResult_eq (point (env s.mem b) 0 1 2 3) q hqz
    simp only [point] at e
    obtain p4 : point (env y.mem b) 0 1 2 3 = point (evalOps addAffineOps (env w.mem b)) 0 1 2 3 := by
      simp only [point]
      rw [ey 0 (.inl (by decide)), ey 1 (.inl (by decide)), ey 2 (.inl (by decide)), ey 3 (.inl (by decide))]
    rw [p4, addAffineOps_formula, w4, w5, w6, wk 0 (.inl (by decide)), wk 1 (.inl (by decide)),
      wk 2 (.inl (by decide)), wk 3 (.inl (by decide)), e, add_smul]
    exact pointAdd_rep h.acc hrq
  obtain y21 : env y.mem b 21 = 0 := by
    rw [ey 21 (.inr (by decide))]
    show env w.mem b 21 = 0
    rw [wk 21 (.inr (by decide))]; exact h.zero
  obtain yent : j + 1 ≤ 64 → ∀ c < 3, ∀ sl : Slot, sl.val = 4 + c →
      env y.mem b sl = combCoord (combCached (j % 32) (magOf (Proof.Ed25519.nib S (sIdx j)))) c := by
    intro hj1 c hc sl hs
    obtain e := dIdx_eq (j := j) (by omega_using [hj1])
    obtain hn : byteAt s.mem b (dIdx j) = Proof.Ed25519.nib S (sIdx j) := by
      rw [e]; exact h.scalar _ (sIdx_lt (by omega_using [hj1]))
    rw [hn] at ly
    exact sel_env (magOf_le8 (Proof.Ed25519.nib_lt S _)) ly sl c hc hs
  obtain ysgn : y.mem.readW (b + BitVec.ofNat 64 SGN) 64 = maskB (decide (byteAt s.mem b (dIdx j) < 8)) := by
    rw [(kz.frame.trans fsel).readW (r := SGNR b) (Region.contains_self _ _)
      (by simp only [List.mem_singleton, forall_eq]; exact Offset.disjoint _ (by decide) (by decide) (by decide))
      (by decide), kv.frame.readW (r := SGNR b) (Region.contains_self _ _)
      (by simp only [List.mem_singleton, forall_eq]; exact Offset.disjoint _ (by decide) (by decide) (by decide))
      (by decide), mu, Mem.readW_writeW_self64]
  obtain yr : Rest combR s y :=
    (rw'.mono (by decide)).trans ((ru.mono (by decide)).trans ((kv.rest.mono (by decide)).trans
      ((kz.rest.mono (by decide)).trans (ry.mono (by decide)))))
  obtain y15 : y.gpr .r15 = BitVec.ofNat 64 j := by
    rw [ry.gpr _ (by decide), kz.rest.gpr _ (by decide), kv.rest.gpr _ (by decide), ru.gpr _ (by decide),
      rw'.gpr _ (by decide), h.r15]
  obtain ysy : y.syms combSym = T := by rw [syy, syv, syu, syw, h.sym]
  -- The end of the step: `r7` nonzero while another step follows.
  obtain fin : ∀ t : State, Ctx8 b t → t.gpr .r15 = BitVec.ofNat 64 (j + 1) →
      t.gpr .r16 = T + BitVec.ofNat 64 (768 * ((j + 1) % 32)) → t.syms combSym = T → env t.mem b 21 = 0 →
      Rep (point (env t.mem b) 0 1 2 3) (accV S j • baseAff) →
      (j + 1 ≤ 64 → ∀ c < 3, ∀ sl : Slot, sl.val = 4 + c →
        env t.mem b sl = combCoord (combCached (j % 32) (magOf (Proof.Ed25519.nib S (sIdx j)))) c) →
      (j + 1 ≤ 64 → t.mem.readW (b + BitVec.ofNat 64 SGN) 64 = maskB (decide (Proof.Ed25519.nib S (sIdx j) < 8))) →
      Rest combR s t → Frame (stepW b) s.mem t.mem →
      WP isa (.block [.subi .r7 .r15 65]) t fun t' => isa.eval (.nonzero .d .r7) t' = some (decide (j + 1 ≠ 65)) ∧
        CombInv s₀ b T S (j + 1) t' := by
    intro t ct t15 t16 tsy t21 tacc tent tsgn tr tf
    refine WP.of_syms (wp_subi (by decide) (by decide) fun t' ut => WP.block_nil fun syt => ⟨?_, ?_⟩)
    · rw [eval_nonzero, ut.gpr, t15, cf.2.2.2]
    · obtain tr' : Rest combR s t' := tr.trans (ut.rest (by decide))
      refine ⟨by omega_using [], by omega_using [hj], ct.of_rest (ut.rest (ws := [.r7]) (by decide)) (by decide),
        by rw [ut.other _ (by decide), t15], by rw [ut.other _ (by decide), t16], by rw [syt, tsy],
        by rw [ut.mem]; exact t21, by rw [ut.mem, Nat.add_sub_cancel]; exact tacc, fun hj1 => ?_, fun hj1 => ?_,
        h.rest.trans tr', h.frame.trans (by rw [ut.mem]; exact tf), fun i hi => ?_⟩
      · rw [ut.mem, Nat.add_sub_cancel]; exact tent hj1
      · rw [ut.mem, Nat.add_sub_cancel]; exact tsgn hj1
      · rw [ut.mem, scal_apart tf hi]; exact h.scalar i hi
  -- The counter and the next step's table.
  rw [show ([.addi .r15 .r15 1] ++ combTableAddr ++ [.subi .r7 .r15 33] : List Instr) =
      [.addi .r15 .r15 1, .li .r3 31, .logic .and .r3 .r15 .r3, .li .r12 768, .mul .r3 .r3 .r12] ++
        ([.adrSym .r16 combSym, .add .r16 .r16 .r3, .subi .r7 .r15 33] : List Instr) from rfl]
  refine WP.seq (WP.append (P := fun z₅ => z₅.gpr .r15 = BitVec.ofNat 64 (j + 1) ∧
      z₅.gpr .r3 = BitVec.ofNat 64 (768 * ((j + 1) % 32)) ∧ Rest [.r15, .r3, .r12] y z₅ ∧ z₅.mem = y.mem ∧
      z₅.syms = y.syms)
    (WP.of_syms (wp_addi (by decide) (by decide) fun z₁ v₁ => wp_li (by decide) fun z₂ v₂ =>
      wp_and fun z₃ v₃ => wp_li (by decide) fun z₄ v₄ => wp_mul fun z₅ v₅ => WP.block_nil fun sy₅ =>
        ⟨by rw [v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide), v₂.other _ (by decide),
            v₁.gpr, y15, cf.1],
          by rw [v₅.gpr, v₄.other _ (by decide), v₄.gpr, v₃.gpr, v₂.gpr, v₂.other _ (by decide), v₁.gpr, y15, cf.1,
            cf.2.1],
          (v₁.rest (by decide)).trans ((v₂.rest (by decide)).trans ((v₃.rest (by decide)).trans
            ((v₄.rest (by decide)).trans (v₅.rest (by decide))))),
          by rw [v₅.mem, v₄.mem, v₃.mem, v₂.mem, v₁.mem], sy₅⟩))
    fun z₅ ⟨z15, z3, zr, zm, zsy⟩ => WP.of_syms (comb_adrSym (by decide) fun z₆ v₆ sy₆ => wp_add fun z₇ v₇ =>
      wp_subi (by decide) (by decide) fun z₈ v₈ => WP.block_nil fun sy₈ => ?_))
  obtain z8r : Rest combR y z₈ := (zr.mono (by decide)).trans ((v₆.rest (by decide)).trans
    ((v₇.rest (by decide)).trans (v₈.rest (by decide))))
  obtain z8m : z₈.mem = y.mem := by rw [v₈.mem, v₇.mem, v₆.mem, zm]
  obtain z8sy : z₈.syms combSym = T := by rw [sy₈, zsy, ysy]
  obtain cz8 : Ctx8 b z₈ := cy.of_rest z8r (by decide)
  obtain z815 : z₈.gpr .r15 = BitVec.ofNat 64 (j + 1) := by
    rw [v₈.other _ (by decide), v₇.other _ (by decide), v₆.other _ (by decide), z15]
  obtain z816 : z₈.gpr .r16 = T + BitVec.ofNat 64 (768 * ((j + 1) % 32)) := by
    rw [v₈.other _ (by decide), v₇.gpr, v₆.gpr, v₆.other _ (by decide), z3, congrFun zsy combSym, ysy]
  obtain z87 : z₈.gpr .r7 = BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 33 := by
    rw [v₈.gpr, v₇.other _ (by decide), v₆.other _ (by decide), z15]
  obtain z8f : Frame (stepW b) s.mem z₈.mem := by rw [z8m]; exact fy'
  obtain zsgn : j + 1 ≤ 64 →
      z₈.mem.readW (b + BitVec.ofNat 64 SGN) 64 = maskB (decide (Proof.Ed25519.nib S (sIdx j) < 8)) := fun hj1 => by
    rw [z8m, ysgn, dIdx_eq (by omega_using [hj1])]
    exact congrArg (fun n => maskB (decide (n < 8))) (h.scalar _ (sIdx_lt (by omega_using [hj1])))
  -- The doublings after step 31.
  refine WP.seq (WP.ite (decide (j = 32)) (by rw [eval_zero, z87, cf.2.2.1]) (fun hb => ?_) (fun hb => ?_))
  · obtain hj32 : j = 32 := of_decide_eq_true hb
    refine WP.mono_syms (combDbls_ok cz8) fun t ⟨rt, ft, pt, kt⟩ syt => fin t (cz8.of_rest rt (by decide))
      (by rw [rt.gpr _ (by decide), z815]) (by rw [rt.gpr _ (by decide), z816]) (by rw [syt, z8sy])
      (by rw [kt 21 (.inr (by decide)), z8m, y21]) ?_ (fun hj1 c hc sl hs => by
        rw [kt sl (.inl ⟨by omega_using [hs], by omega_using [hs, hc]⟩), z8m]; exact yent hj1 c hc sl hs)
      (fun hj1 => by
        rw [ft.readW (r := SGNR b) (Region.contains_self _ _)
          (by simp only [List.mem_singleton, forall_eq]; exact Offset.disjoint _ (by decide) (by decide) (by decide))
          (by decide)]
        exact zsgn hj1)
      ((yr.trans z8r).trans (rt.mono (by decide))) (z8f.trans (ft.mono (by simp)))
    subst hj32
    rw [pt, z8m, accV_32]
    obtain a := dbl4_rep (Rep.proj acc')
    rw [show ((16 : Nat) • ((accV S (32 - 1) + Proof.Ed25519.sdig S (sIdx (32 - 1)) * 256 ^ ((32 - 1) % 32)) •
        baseAff) : Edwards.EPoint Proof.Ed25519.dZ) = (16 * (accV S 31 + Proof.Ed25519.sdig S (sIdx 31) * 256 ^ 31)) • baseAff by
      rw [← natCast_zsmul, smul_smul]; rfl] at a
    exact a
  · obtain hj32 : j ≠ 32 := of_decide_eq_false hb
    refine WP.block_nil (fin z₈ cz8 z815 z816 z8sy (by rw [z8m, y21]) ?_ (fun hj1 c hc sl hs => by
      rw [z8m]; exact yent hj1 c hc sl hs) zsgn (yr.trans z8r) z8f)
    rw [z8m, accV_step h1 hj hj32]
    exact acc'

/-! ## The scalar's nibbles -/

/-- The scalar's nibbles in the working space. -/
abbrev scalR (b : Addr) : Region := ⟨b + BitVec.ofNat 64 SCAL, 64⟩

private theorem nib_facts : ∀ x : BitVec 8,
    ((BitVec.ofNat 64 x.toNat &&& BitVec.ofNat 64 15).setWidth 8).toNat = x.toNat / 16 ^ 0 % 16 ∧
      ((BitVec.ofNat 64 x.toNat >>> 4).setWidth 8).toNat = x.toNat / 16 ^ 1 % 16 := by
  decide

/-- The copy's invariant after `k` bytes. -/
structure CopyInv (s₀ : State) (b P : Addr) (k : Nat) (t : State) : Prop where
  rest : Rest [.r7, .r8, .r9] s₀ t
  r7 : t.gpr .r7 = BitVec.ofNat 64 15
  frame : Frame [scalR b] s₀.mem t.mem
  nibs : ∀ i < 2 * k, nibC t.mem b i = nibAt s₀.mem P i

theorem combCopy_ok {s : State} {b P : Addr} (hc : Ctx8 b s) (hp : s.gpr .r14 = P)
    (hr : ∀ k < 32, InRegions (s.rd ++ s.wr) (P + BitVec.ofNat 64 k) 1)
    (hsep : (⟨P, 32⟩ : Region).Disjoint (scalR b)) :
    WP isa (.block combCopy) s fun t => Rest [.r7, .r8, .r9] s t ∧ Frame [scalR b] s.mem t.mem ∧
      ∀ i < 64, nibC t.mem b i = nibAt s.mem P i := by
  have hS : SCAL = 1152 := rfl
  obtain src : ∀ k < 32, ∀ m : Mem, Frame [scalR b] s.mem m →
      m (P + BitVec.ofNat 64 k) = s.mem (P + BitVec.ofNat 64 k) := fun k hk m hf =>
    hf _ fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact fun hc' => hsep _ (Offset.contains_base P (by omega_using [hk]) (by omega_using [hk])) hc'
  obtain ne : ∀ i e, i < 64 → e < 64 → i ≠ e →
      b + BitVec.ofNat 64 (SCAL + i) ≠ b + BitVec.ofNat 64 (SCAL + e) := fun i e hi he hie h =>
    Offset.disjoint b (d := SCAL + i) (n := 1) (e := SCAL + e) (k := 1)
      (by omega_using [hie]) (by omega_using [hS, hi]) (by omega_using [hS, he]) _ (Region.contains_self _ _) (h ▸ Region.contains_self _ _)
  unfold combCopy
  rw [List.singleton_append]
  refine wp_li (by decide) fun s₀ u₀ => ?_
  refine WP.mono (wp_range_flatMap (M := isa) (CopyInv s b P) (fun k t hk h => ?_) 32 le_rfl s₀
    ⟨u₀.rest (by decide), u₀.gpr, by rw [u₀.mem]; exact Frame.refl _ _,
      fun i hi => absurd hi (by omega_using [])⟩) fun t h => ⟨h.rest, h.frame, fun i hi => h.nibs i (by omega_using [hi])⟩
  obtain hct : Ctx8 b t := hc.of_rest h.rest (by decide)
  unfold combNibbles
  refine wp_lbz (a := P + BitVec.ofNat 64 k) (by decide) (by omega_using [hk])
    (by rw [h.rest.gpr _ (by decide), hp]) (by rw [h.rest.rd, h.rest.wr]; exact hr k hk) fun t₁ u₁ => ?_
  obtain v1 : t₁.gpr .r8 = BitVec.ofNat 64 (s.mem (P + BitVec.ofNat 64 k)).toNat := by
    rw [u₁.gpr, src k hk _ h.frame]
  refine wp_and fun t₂ u₂ => ?_
  refine wp_stb (a := b + BitVec.ofNat 64 (SCAL + 2 * k)) (by decide) (by omega_using [hS, hk])
    (by rw [u₂.other _ (by decide), u₁.other _ (by decide), hct.r6]) (by rw [u₂.wr, u₁.wr]; exact hct.inW (by omega_using [hS, hk]))
    fun t₃ u₃ => ?_
  refine comb_lsr (by decide) fun t₄ u₄ => ?_
  refine wp_stb (a := b + BitVec.ofNat 64 (SCAL + (2 * k + 1))) (by decide) (by omega_using [hS, hk])
    (by rw [u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), hct.r6, Nat.add_assoc])
    (by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr]; exact hct.inW (by omega_using [hS, hk])) fun t₅ u₅ => WP.block_nil ?_
  obtain nf := nib_facts (s.mem (P + BitVec.ofNat 64 k))
  obtain lt16 : ∀ n, nibAt s.mem P n < 2 ^ 8 := fun n => Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  obtain b2 : (t₂.gpr .r9).setWidth 8 = BitVec.ofNat 8 (nibAt s.mem P (2 * k)) := by
    apply BitVec.eq_of_toNat_eq
    rw [u₂.gpr, v1, u₁.other _ (by decide), h.r7, nf.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt16 _), nibAt,
      show 2 * k / 2 = k by omega_using [], show 2 * k % 2 = 0 by omega_using []]
  obtain b4 : (t₄.gpr .r9).setWidth 8 = BitVec.ofNat 8 (nibAt s.mem P (2 * k + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [u₄.gpr, u₃.gpr, u₂.other _ (by decide), v1, nf.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt16 _), nibAt,
      show (2 * k + 1) / 2 = k by omega_using [], show (2 * k + 1) % 2 = 1 by omega_using []]
  obtain m5 : t₅.mem = (t.mem.writeW (b + BitVec.ofNat 64 (SCAL + 2 * k)) (BitVec.ofNat 8 (nibAt s.mem P (2 * k)))).writeW
      (b + BitVec.ofNat 64 (SCAL + (2 * k + 1))) (BitVec.ofNat 8 (nibAt s.mem P (2 * k + 1))) := by
    rw [u₅.mem, b4, u₄.mem, u₃.mem, b2, u₂.mem, u₁.mem]
  refine ⟨h.rest.trans ((u₁.rest (by decide)).trans ((u₂.rest (by decide)).trans ((u₃.rest _).trans
      ((u₄.rest (by decide)).trans (u₅.rest _))))),
    by rw [u₅.gpr, u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), h.r7],
    ?_, fun i hi => ?_⟩
  · rw [m5]
    exact (h.frame.writeW (List.mem_singleton_self _) _
      (Offset.contains b (d := SCAL + 2 * k) (n := 1) (e := SCAL) (k := 64) (by omega_using []) (by omega_using [hk]) (by omega_using [hS]))).writeW
      (List.mem_singleton_self _) _
      (Offset.contains b (d := SCAL + (2 * k + 1)) (n := 1) (e := SCAL) (k := 64) (by omega_using []) (by omega_using [hk]) (by omega_using [hS]))
  · unfold nibC byteAt
    rw [m5, VG.WriteBytes.writeW8_apply, VG.WriteBytes.writeW8_apply]
    by_cases h1 : i = 2 * k + 1
    · subst h1
      rw [ite_eq_left rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt16 _)]
    · rw [ite_eq_right (ne i _ (by omega_using [hk, hi]) (by omega_using [hk]) h1)]
      by_cases h0 : i = 2 * k
      · subst h0
        rw [ite_eq_left rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt16 _)]
      · rw [ite_eq_right (ne i _ (by omega_using [hk, hi]) (by omega_using [hk]) h0)]
        exact h.nibs i (by omega_using [hi, h1, h0])



/-! ## The loop -/

/-- The loop, from step `j₀` to the end. -/
theorem combSteps_ok {s₀ s : State} {b T : Addr} {S j₀ : Nat} (E : CombEnv s₀ b T)
    (h : CombInv s₀ b T S j₀ s) (hj₀ : j₀ ≤ 64) :
    WP isa (.loop combStep (.nonzero .d .r7)) s fun t => CombInv s₀ b T S 65 t := by
  apply WP.loop (fun n t => CombInv s₀ b T S (65 - n) t ∧ 0 < n ∧ n ≤ 64) (n := 65 - j₀)
  · intro n t ⟨ht, hn0, hn⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega_using [hn0]⟩
    refine WP.mono (combStep_ok E ht (by omega_using [])) fun u ⟨ue, hu⟩ => ?_
    by_cases hk : k = 0
    · subst hk
      exact Or.inl ⟨by rw [ue]; rfl, hu⟩
    · refine Or.inr ⟨by rw [ue]; simp only [show 65 - (k + 1) + 1 ≠ 65 by omega_using [hk], ne_eq,
        not_false_eq_true, decide_true], k, by omega_using [], ?_, by omega_using [hk], by omega_using [hn]⟩
      rw [show 65 - k = 65 - (k + 1) + 1 by omega_using [hn]]; exact hu
  · exact ⟨by rw [show 65 - (65 - j₀) = j₀ by omega_using [hj₀]]; exact h, by omega_using [hj₀, h.lo],
      by omega_using [h.lo]⟩

/-! ## The first step's table, digit and entry -/

private theorem tbl_fact : ∀ k ≤ 1,
    (BitVec.ofNat 64 k &&& BitVec.ofNat 64 31) * BitVec.ofNat 64 768 = BitVec.ofNat 64 (768 * (k % 32)) := by
  decide

/-- The address of table `k ≤ 1` into `r16`. -/
theorem combTableAddr_ok {s : State} {T : Addr} {k : Nat} (hk : k ≤ 1) (h15 : s.gpr .r15 = BitVec.ofNat 64 k)
    (hsy : s.syms combSym = T) :
    WP isa (.block combTableAddr) s fun t => t.gpr .r16 = T + BitVec.ofNat 64 (768 * (k % 32)) ∧
      Rest [.r3, .r12, .r16] s t ∧ t.mem = s.mem ∧ t.syms = s.syms := by
  rw [show combTableAddr = [.li .r3 31, .logic .and .r3 .r15 .r3, .li .r12 768, .mul .r3 .r3 .r12] ++
      ([.adrSym .r16 combSym, .add .r16 .r16 .r3] : List Instr) from rfl]
  refine WP.append (P := fun z => z.gpr .r3 = BitVec.ofNat 64 (768 * (k % 32)) ∧ Rest [.r3, .r12] s z ∧
      z.mem = s.mem ∧ z.syms = s.syms)
    (WP.of_syms (wp_li (by decide) fun z₁ v₁ => wp_and fun z₂ v₂ => wp_li (by decide) fun z₃ v₃ =>
      wp_mul fun z₄ v₄ => WP.block_nil fun sy => ⟨?_, (v₁.rest (by decide)).trans ((v₂.rest (by decide)).trans
        ((v₃.rest (by decide)).trans (v₄.rest (by decide)))), by rw [v₄.mem, v₃.mem, v₂.mem, v₁.mem], sy⟩))
    fun z ⟨z3, zr, zm, zsy⟩ => WP.of_syms (comb_adrSym (by decide) fun z₅ v₅ sy₅ => wp_add fun z₆ v₆ =>
      WP.block_nil fun sy₆ => ⟨?_, (zr.mono (by decide)).trans ((v₅.rest (by decide)).trans (v₆.rest (by decide))),
        by rw [v₆.mem, v₅.mem, zm], by rw [sy₆, zsy]⟩)
  · rw [v₄.gpr, v₃.other _ (by decide), v₃.gpr, v₂.gpr, v₁.other _ (by decide), v₁.gpr, h15, tbl_fact k hk]
  · rw [v₆.gpr, v₅.gpr, v₅.other _ (by decide), z3, congrFun zsy combSym, hsy]

/-! ## The start -/

private def combStartCheck (p : Spec.Ed25519.Point) : Bool :=
  combStart.X * p.Z == p.X && combStart.Y * p.Z == p.Y && p.Z != 0

private theorem combStart_check :
    combStartCheck (Spec.Ed25519.pointMul combA Spec.Ed25519.basePoint) = true := by
  decide +kernel

theorem combStart_ok : Rep combStart (combA • baseAff) := by
  obtain hp := pointMul_rep combA basePoint_rep
  have hc := combStart_check
  simp only [combStartCheck, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨hx, hy⟩, _⟩ := hc
  exact Proof.Ed25519.combPt_rep (q := combStartAff) hp hx hy

/-- `p` and `q` are the same projective point, and `q`'s `T` is `XY / Z`. -/
private def projCheck (p q : Spec.Ed25519.Point) : Bool :=
  q.X * p.Z == p.X * q.Z && q.Y * p.Z == p.Y * q.Z && q.T * q.Z == q.X * q.Y && q.Z != 0

private theorem combStart_dbl_check :
    projCheck (Spec.Ed25519.pointMul (17 * Proof.Ed25519.combGVal) Spec.Ed25519.basePoint) (dblN combStart 4) = true := by
  decide +kernel

theorem rep_unique {p : Spec.Ed25519.Point} {a a' : Edwards.EPoint Proof.Ed25519.dZ} (h : Rep p a) (h' : Rep p a') :
    a = a' :=
  Edwards.EPoint.ext (mul_right_cancel₀ h.z (h.x.symm.trans h'.x)) (mul_right_cancel₀ h.z (h.y.symm.trans h'.y))

/-- Four doublings of the start are `[17 G]B`. -/
theorem combStart_16 : ((16 * combA : Nat) : ℤ) • baseAff = ((17 * Proof.Ed25519.combGVal : Nat) : ℤ) • baseAff := by
  obtain hp := pointMul_rep (17 * Proof.Ed25519.combGVal) basePoint_rep
  have hc := combStart_dbl_check
  simp only [projCheck, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hx, hy⟩, ht⟩, hz⟩ := hc
  obtain h1 : Rep (dblN combStart 4) ((17 * Proof.Ed25519.combGVal) • baseAff) :=
    hp.of_proj (fun e => hz (toZ_inj.1 e))
      (by rw [← toZ_mul, ← toZ_mul, hx]) (by rw [← toZ_mul, ← toZ_mul, hy]) (by rw [← toZ_mul, ← toZ_mul, ht])
  obtain h2 := dbl4_rep (Rep.proj combStart_ok)
  rw [natCast_zsmul, natCast_zsmul, mul_nsmul']
  exact (rep_unique h1 h2).symm

/-- The accumulator after the last step is `[S]B`. -/
theorem accV_64 {S : Nat} (hS : S < 2 ^ 256) : accV S 64 • baseAff = S • baseAff := by
  obtain t := Proof.Ed25519.comb_total hS
  obtain e : accV S 64 = ((16 * combA : Nat) : ℤ) - ((17 * Proof.Ed25519.combGVal : Nat) : ℤ) + S := by
    simp only [accV, show ¬(64 < 32) by decide, ↓reduceIte, show 64 - 32 = 32 by decide]
    push_cast
    linear_combination t
  rw [e, add_smul, sub_smul, combStart_16, sub_self, zero_add, natCast_zsmul]

/-! ## The comb -/

/-- The comb's body, for the scalar `S` whose nibbles are at `SCAL`. -/
theorem combBody_ok {u : State} {b T : Addr} {S : Nat} (cuu : Ctx8 b u) (hT : TblAt u T)
    (hsym : u.syms combSym = T) (apart : (TBL T).Disjoint ⟨b, 8192⟩) (hS : S < 2 ^ 256)
    (hn : ∀ i < 64, nibC u.mem b i = Proof.Ed25519.nib S i) :
    WP isa combBody u fun t => Rest combR u t ∧ Frame (stepW b) u.mem t.mem ∧
      Rep (point (env t.mem b) 0 1 2 3) (S • baseAff) := by
  rw [combBody, combInit]
  refine WP.seq (WP.mono_syms (fieldCode_ok _ cuu.ctx) fun v ⟨kv, ev⟩ syv => ?_)
  obtain cv : Ctx8 b v := cuu.of_keep kv
  obtain fv : Frame (stepW b) u.mem v.mem := kv.frame.mono (by simp)
  obtain hTv : TblAt v T := hT.of_frame (by rw [kv.rest.rd, kv.rest.wr]) fv (tbl_stepW apart)
  obtain sv : v.syms combSym = T := by rw [syv, hsym]
  obtain v21 : env v.mem b 21 = 0 := by rw [ev]; simp [constPointOps, evalOps, evalOp]
  obtain vpt : point (env v.mem b) 0 1 2 3 = combStart := by
    rw [ev, evalOps, List.foldl_append, ← evalOps, ← evalOps, (env_constPoint _ _).1]
  rw [combFirst]
  simp only [List.append_assoc]
  -- `r15 = 0`, table 0, and step 0's digit and entry.
  refine WP.seq (WP.append (P := fun t => Upd v t .r15 (BitVec.ofNat 64 0) ∧ t.syms = v.syms)
    (WP.mono_syms (wp_li (by decide) fun t ut => WP.block_nil ut) fun t ut sy => ⟨ut, sy⟩) fun v₁ ⟨uv₁, sy₁⟩ => ?_)
  obtain c₁ : Ctx8 b v₁ := cv.of_rest (uv₁.rest (ws := [.r15]) (by decide)) (by decide)
  refine WP.append (WP.mono_syms (combTableAddr_ok (T := T) (k := 0) (by decide) uv₁.gpr (by rw [sy₁, sv]))
    fun v₂ h₂ sy₂ => And.intro h₂ sy₂) fun v₂ ⟨⟨g₂, r₂, m₂, _⟩, sy₂⟩ => ?_
  obtain c₂ : Ctx8 b v₂ := c₁.of_rest r₂ (by decide)
  refine WP.append (WP.mono_syms (combDigit_ok c₂ (j := 0) (by decide)
    (by rw [r₂.gpr _ (by decide), uv₁.gpr])) fun v₃ h₃ sy₃ => And.intro h₃ sy₃) fun v₃ ⟨⟨r₃, m₃, gm₃, g31₃⟩, sy₃⟩ => ?_
  obtain x0 : byteAt v₂.mem b (dIdx 0) = Proof.Ed25519.nib S (sIdx 0) := by
    rw [m₂, uv₁.mem, dIdx_eq (by decide), ← hn _ (sIdx_lt (by decide))]
    exact byte_apart fv (by decide) (by decide)
  rw [x0] at m₃ gm₃ g31₃
  obtain c₃ : Ctx8 b v₃ := c₂.of_rest r₃ (by decide)
  obtain f₃ : Frame [SGNR b] v₂.mem v₃.mem := by
    rw [m₃]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  obtain fv₃ : Frame (stepW b) u.mem v₃.mem := by
    refine fv.trans ?_
    rw [← uv₁.mem, ← m₂]
    exact f₃.mono (by simp)
  obtain hT₃ : TblAt v₃ T := hT.of_frame (by rw [r₃.rd, r₃.wr, r₂.rd, r₂.wr, uv₁.rd, uv₁.wr, kv.rest.rd, kv.rest.wr])
    fv₃ (tbl_stepW apart)
  obtain hsel : SelCtx b T 0 (magOf (Proof.Ed25519.nib S (sIdx 0))) v₃ :=
    ⟨c₃, by rw [r₃.gpr _ (by decide), g₂], gm₃, g31₃, hT₃, apart⟩
  refine WP.append (WP.mono_syms (combSelect_ok hsel (by decide)) fun v₄ h₄ sy₄ => And.intro h₄ sy₄)
    fun v₄ ⟨⟨r₄, f₄, l₄⟩, sy₄⟩ => ?_
  obtain c₄ : Ctx8 b v₄ := c₃.of_rest r₄ (by decide)
  -- `r15 = 1` and table 1.
  refine WP.append (P := fun t => Upd v₄ t .r15 (BitVec.ofNat 64 1) ∧ t.syms = v₄.syms)
    (WP.mono_syms (wp_li (by decide) fun t ut => WP.block_nil ut) fun t ut sy => ⟨ut, sy⟩) fun v₅ ⟨uv₅, sy₅⟩ => ?_
  obtain c₅ : Ctx8 b v₅ := c₄.of_rest (uv₅.rest (ws := [.r15]) (by decide)) (by decide)
  refine WP.mono_syms (combTableAddr_ok (T := T) (k := 1) (by decide) uv₅.gpr (by rw [sy₅, sy₄, sy₃, sy₂, sy₁, sv]))
    fun v₆ ⟨g₆, r₆, m₆, _⟩ sy₆ => ?_
  obtain c₆ : Ctx8 b v₆ := c₅.of_rest r₆ (by decide)
  obtain fsel : Frame [FA b] v₃.mem v₄.mem :=
    f₄.sub fun r hr => ⟨FA b, List.mem_singleton_self _, by
      rw [List.mem_singleton.mp hr]; exact Offset.sub _ (by decide) (by decide)⟩
  obtain m₆' : v₆.mem = v₄.mem := by rw [m₆, uv₅.mem]
  obtain fv₆ : Frame (stepW b) u.mem v₆.mem := by rw [m₆']; exact fv₃.trans (fsel.mono (by simp))
  obtain e₆ : ∀ sl : Slot, (sl.val < 4 ∨ 7 ≤ sl.val) → env v₆.mem b sl = env v.mem b sl := fun sl hs => by
    rw [m₆', sel_slots f₄ sl hs, env_keep f₃ sl fun r hr => by
        rw [List.mem_singleton.mp hr]; exact slot_apart sl (by simp only [offset, SGN]; omega_using []) (by decide),
      m₂, uv₁.mem]
  obtain I : CombInv u b T S 1 v₆ := by
    refine ⟨by decide, by decide, c₆, by rw [r₆.gpr _ (by decide), uv₅.gpr], by rw [g₆], by rw [sy₆, sy₅, sy₄, sy₃, sy₂, sy₁, sv],
      by rw [e₆ 21 (.inr (by decide))]; exact v21, ?_, fun _ c hc sl hs => ?_, fun _ => ?_,
      ((kv.rest.mono (by decide)).trans ((uv₁.rest (by decide)).trans ((r₂.mono (by decide)).trans
        ((r₃.mono (by decide)).trans ((r₄.mono (by decide)).trans ((uv₅.rest (by decide)).trans (r₆.mono (by decide)))))))),
      fv₆, fun i hi => by rw [scal_apart fv₆ hi]; exact hn i hi⟩
    · obtain p6 : point (env v₆.mem b) 0 1 2 3 = point (env v.mem b) 0 1 2 3 := by
        simp only [point]
        rw [e₆ 0 (.inl (by decide)), e₆ 1 (.inl (by decide)), e₆ 2 (.inl (by decide)), e₆ 3 (.inl (by decide))]
      rw [p6, vpt, show 1 - 1 = 0 from rfl, accV, ite_eq_left (by decide)]
      simpa only [Proof.Ed25519.oddSumZ, add_zero, natCast_zsmul] using combStart_ok
    · rw [m₆']
      exact sel_env (magOf_le8 (Proof.Ed25519.nib_lt S _)) l₄ sl c hc hs
    · rw [m₆', fsel.readW (r := SGNR b) (Region.contains_self _ _)
        (by simp only [List.mem_singleton, forall_eq]; exact Offset.disjoint _ (by decide) (by decide) (by decide))
        (by decide), m₃, Mem.readW_writeW_self64]
  refine WP.mono (combSteps_ok ⟨hT, apart⟩ I (by decide)) fun t ht => ⟨ht.rest, ht.frame, ?_⟩
  rw [← accV_64 hS]
  exact ht.acc


/-! ## The function -/

/-- Where the comb saves `lr`. -/
abbrev LRCR (b : Addr) : Region := ⟨b + BitVec.ofNat 64 LRC, 8⟩

/-- `vg_ed25519_comb`: the comb, `lr` saved and restored. -/
theorem combFn_ok {u : State} {b T : Addr} {S : Nat} (cuu : Ctx8 b u) (hT : TblAt u T)
    (hsym : u.syms combSym = T) (apart : (TBL T).Disjoint ⟨b, 8192⟩) (hS : S < 2 ^ 256)
    (hn : ∀ i < 64, nibC u.mem b i = Proof.Ed25519.nib S i) :
    WP isa combFn u fun t => Rest combR u t ∧ Frame (LRCR b :: stepW b) u.mem t.mem ∧
      Rep (point (env t.mem b) 0 1 2 3) (S • baseAff) := by
  have hL : LRC = 1552 := rfl
  unfold combFn
  refine WP.callOf ?_
  obtain ce : Ctx8 b u.callEntry :=
    ⟨by rw [State.callEntry_gpr _ (by decide), cuu.r6], by rw [State.callEntry_wr]; exact cuu.wr⟩
  obtain e1 := Upd.write u.callEntry .r3 u.callEntry.lr
  obtain c1 : Ctx8 b (u.callEntry.write .r3 u.callEntry.lr) := ce.of_rest (e1.rest (ws := [.r3]) (by decide)) (by decide)
  refine WP.seq (WP.of_syms (WP.cons exec_mflr (comb_std (a := b + BitVec.ofNat 64 LRC) (by decide) ⟨by decide, by decide⟩
    (by rw [c1.r6]) (c1.inW (by decide)) fun e₂ ue₂ => WP.block_nil fun sy₂ => ?_)))
  obtain c2 : Ctx8 b e₂ := c1.of_rest (ue₂.rest []) (by decide)
  obtain fe₂ : Frame [LRCR b] u.mem e₂.mem := by
    rw [ue₂.mem, e1.mem]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  obtain hTe : TblAt e₂ T := hT.of_frame (by rw [ue₂.rd, ue₂.wr, e1.rd, e1.wr]; rfl) fe₂ (by
    simp only [List.mem_singleton, forall_eq]; exact apart.sub_right (Offset.sub_base _ (by decide)))
  obtain lrv : e₂.mem.readW (b + BitVec.ofNat 64 LRC) 64 = u.callEntry.lr := by
    rw [ue₂.mem, e1.gpr, Mem.readW_writeW_self64]
  obtain ne : ∀ i < 64, nibC e₂.mem b i = Proof.Ed25519.nib S i := fun i hi => by
    rw [← hn i hi]
    unfold nibC byteAt
    refine congrArg _ (fe₂ _ fun r hr => ?_)
    rw [List.mem_singleton.mp hr]
    exact fun hc => Offset.disjoint b (d := SCAL + i) (n := 1) (e := LRC) (k := 8) (.inl (by
      simp only [SCAL, hL]; omega_using [hi])) (by simp only [SCAL]; omega_using [hi]) (by decide) _ (Region.contains_self _ _) hc
  refine WP.seq (WP.mono (combBody_ok c2 hTe (by rw [sy₂]; exact hsym) apart hS ne) fun t ⟨rt, ft, pt⟩ => ?_)
  obtain ct : Ctx8 b t := c2.of_rest rt (by decide)
  obtain lrt : t.mem.readW (b + BitVec.ofNat 64 LRC) 64 = u.callEntry.lr := by
    rw [ft.readW (r := LRCR b) (Region.contains_self _ _) (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Offset.disjoint _ (.inr (by simp only [hL, SGN]; omega_using [])) (by decide) (by decide)
      · exact Offset.disjoint _ (.inr (by simp only [hL]; omega_using [])) (by decide) (by decide)) (by decide), lrv]
  refine comb_ld (a := b + BitVec.ofNat 64 LRC) (by decide) ⟨by decide, by decide⟩ (by rw [ct.r6])
    (ct.inR (by decide)) fun t₁ ut₁ => WP.cons exec_mtlr (WP.block_nil ⟨by rw [ut₁.gpr, lrt], ?_, ?_, ?_⟩)
  · obtain r1 : Rest combR u t₁ :=
      (((State.callEntry_rest u).mono (by decide)).trans ((e1.rest (by decide)).trans ((ue₂.rest _).trans
        (rt.trans (ut₁.rest (by decide))))))
    exact ⟨fun r hr => r1.gpr r hr, r1.rd, r1.wr, r1.sp⟩
  · show Frame _ u.mem t₁.mem
    rw [ut₁.mem]
    exact (fe₂.mono (by simp)).trans (ft.mono (by simp))
  · show Rep (point (env t₁.mem b) 0 1 2 3) _
    rw [ut₁.mem]; exact pt

/-! ## The multiplication -/

/-- What `combMultiply` writes: the scalar's nibbles, `lr`'s slot, the sign's mask and the field
area. -/
abbrev combW (b : Addr) : List Region := scalR b :: LRCR b :: stepW b

/-- The registers `combMultiply` writes. -/
abbrev stepR : List Reg := combR

theorem combMultiply_ok {s : State} {b P T : Addr} (hc : Ctx8 b s) (hp : s.gpr .r14 = P)
    (hr : ∀ k < 32, InRegions (s.rd ++ s.wr) (P + BitVec.ofNat 64 k) 1)
    (hsep : (⟨P, 32⟩ : Region).Disjoint ⟨b, 8192⟩)
    (hT : TblAt s T) (hsym : s.syms combSym = T) (apart : (TBL T).Disjoint ⟨b, 8192⟩) :
    WP isa combMultiply s fun t => Rest stepR s t ∧ Frame (combW b) s.mem t.mem ∧
      Rep (point (env t.mem b) 0 1 2 3)
        (Spec.Ed25519.decodeLE (Spec.Ed25519.bytesAt s.mem P 32) • baseAff) := by
  obtain sub : (scalR b).Sub ⟨b, 8192⟩ := Offset.sub_base _ (by decide)
  rw [combMultiply]
  refine WP.seq (WP.mono_syms (combCopy_ok hc hp hr (hsep.sub_right sub)) fun u ⟨ru, fu, cu⟩ syu => ?_)
  obtain hTu : TblAt u T := hT.of_frame (by rw [ru.rd, ru.wr]) fu fun r hr => by
    rw [List.mem_singleton.mp hr]; exact apart.sub_right sub
  refine WP.mono (combFn_ok (hc.of_rest ru (by decide)) hTu (by rw [syu, hsym]) apart
    (Proof.Ed25519.decodeLE_lt32 s.mem P) fun i hi => by rw [cu i hi, nibAt_eq _ _ hi])
    fun t ⟨rt, ft, pt⟩ => ⟨(ru.mono (by decide)).trans rt, (fu.mono (by simp)).trans (ft.mono (by simp)), pt⟩

end VG.Proof.Ed25519.PPC64LE
