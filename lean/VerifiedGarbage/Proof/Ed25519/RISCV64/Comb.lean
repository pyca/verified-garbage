module

-- separate module: its proofs build in parallel with `Encode`'s and `VerifyFn`'s, which `ScalarBase` also imports
public import VerifiedGarbage.Impl.Ed25519.RISCV64.Comb
public import VerifiedGarbage.Proof.Ed25519.RISCV64.WindowDigit
public import VerifiedGarbage.Proof.X25519.RISCV64.Field
public import VerifiedGarbage.Proof.X25519.RISCV64.Instr
public import VerifiedGarbage.Proof.Framework.RISCV64.Steps
public import VerifiedGarbage.Proof.Ed25519.RISCV64.PointPowers
public import VerifiedGarbage.Proof.Ed25519.Comb26
public import VerifiedGarbage.Proof.Framework.RISCV64.Interleave
public import VerifiedGarbage.Proof.Ed25519.Group.Extended
public import VerifiedGarbage.Spec.Ed25519.Contract
public import VerifiedGarbage.Proof.Ed25519.CombDigits
public import VerifiedGarbage.Proof.Ed25519.Group.Double
public import VerifiedGarbage.Proof.Ed25519.DblPoint
import VerifiedGarbage.Proof.X25519.RISCV64.R64.Ladder
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Ed25519.RISCV64.PointMul
import VerifiedGarbage.Proof.Framework.RISCV64.Syms
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Framework.RISCV64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.Ed25519.ScalarBytes
public import VerifiedGarbage.Proof.X25519.RISCV64.R64.Mul
public import VerifiedGarbage.Proof.X448.RISCV64.R64.Basic
public import VerifiedGarbage.Impl.Ed25519.RISCV64.ScalarBase
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.RISCV64.Consts
public import VerifiedGarbage.Proof.Framework.RISCV64.Call
public import VerifiedGarbage.Proof.Framework.RISCV64.Inline

/-! ### `Ed25519.RISCV64.BaseContract`, which this module and modules that import it used -/

section

/-!
# `vg_ed25519_scalar_base` on RISC-V: its contract

The precondition by register (`BasePre`), with the comb's table, the static
`combSym`, at `TBL`; the contract of the internal function (`baseRV`), and
what its proof gives (`BaseOk`, proven by `ScalarBase.lean`'s `base_ok`), so
that the functions that call it need not import the comb's proofs; the
table's facts under `abi.withConsts combConsts` (`tbl_of_consts`,
`rd_of_consts`), and the precondition on entry to a call (`basePre_call`).
-/

@[expose] public section

namespace VG.Proof.Ed25519.RISCV64

open VG VG.RISCV64 VG.Impl.Ed25519.RISCV64
open VG.Spec.Ed25519 (bytesAt)

/-- The region of the comb's tables at `T`. -/
abbrev TBL (T : Addr) : Region := ⟨T, 41472⟩

/-- The precondition, by register: `out` in `a0`, `scalar` in `a1`, `scratch`, aligned, in `a2`. -/
structure BasePre (s : State) : Prop where
  rd : s.rd = [⟨s.gpr .a1, 32⟩, TBL (s.syms combSym)]
  wr : s.wr = [⟨s.gpr .a0, 32⟩, ⟨s.gpr .a2, 8192⟩]
  al : (s.gpr .a2).toNat % 8 = 0
  out_ws : (⟨s.gpr .a0, 32⟩ : Region).Disjoint ⟨s.gpr .a2, 8192⟩
  sc_ws : (⟨s.gpr .a1, 32⟩ : Region).Disjoint ⟨s.gpr .a2, 8192⟩
  tal : (s.syms combSym).toNat % 8 = 0
  tfit : (s.syms combSym).toNat + 41472 ≤ 2 ^ 64
  words : ∀ q < 27 * 192, s.mem.readW (s.syms combSym + BitVec.ofNat 64 (8 * q)) 64 = tblWord q
  tbl_ws : (TBL (s.syms combSym)).Disjoint ⟨s.gpr .a2, 8192⟩

/-- `vg_ed25519_scalar_base`'s contract by register, an internal function's: `BasePre`. -/
def baseRV : Contract isa where
  pre := BasePre
  post s s' := bytesAt s'.mem (s.gpr .a0) 32 = Spec.Ed25519.scalarBase (bytesAt s.mem (s.gpr .a1) 32)
  pub s₁ s₂ := s₁.gpr .a0 = s₂.gpr .a0 ∧ s₁.gpr .a1 = s₂.gpr .a1 ∧ s₁.gpr .a2 = s₂.gpr .a2 ∧ s₁.sp = s₂.sp ∧
    s₁.syms combSym = s₂.syms combSym

/-- What the proof of `vg_ed25519_scalar_base` gives. -/
def BaseOk : Prop := ∀ s, baseRV.pre s → ∃ t s', Exec isa scalarBase s t s' ∧ abiPreserved s s' ∧ baseRV.post s s'

theorem combWords_length : combWords.length = 27 * 192 := by simp [combWords]

theorem combWords_getD {q : Nat} (hq : q < 27 * 192) : combWords.getD q 0 = tblWord q := by
  simp [combWords, hq]

/-- What `abi.withConsts [(combSym, ws)]` says of the comb's table, for words `ws` of `tblWord`. -/
theorem tbl_of_consts' {st : Nat} {s : State} {ws : List (BitVec 64)} (hl : ws.length = 27 * 192)
    (hg : ∀ q < 27 * 192, ws.getD q 0 = tblWord q) (h : ConstsOk [(combSym, ws)] st s) :
    TBL (s.syms combSym) ∈ s.rd ∧ (s.syms combSym).toNat % 8 = 0 ∧ (s.syms combSym).toNat + 41472 ≤ 2 ^ 64 ∧
      (∀ q < 27 * 192, s.mem.readW (s.syms combSym + BitVec.ofNat 64 (8 * q)) 64 = tblWord q) ∧
      (∀ r ∈ s.wr, (TBL (s.syms combSym)).Disjoint r) ∧
      ∀ r ∈ RISCV64.abi.reserved st s, (TBL (s.syms combSym)).Disjoint r := by
  have hrd := h.rd1
  have hfit := h.fit List.mem_cons_self
  have hal := h.aligned List.mem_cons_self
  have hd : (∀ r ∈ s.wr, Region.Disjoint ⟨s.syms combSym, 8 * ws.length⟩ r) ∧
      ∀ r ∈ RISCV64.abi.reserved st s, Region.Disjoint ⟨s.syms combSym, 8 * ws.length⟩ r :=
    (h.2.2.1 _ List.mem_cons_self).2
  rw [hl] at hrd hfit hd
  refine ⟨hrd, by omega_using [hal], hfit, fun q hq => ?_, hd.1, hd.2⟩
  rw [h.held1 q (by rw [hl]; exact hq), hg q hq]

/-- What `abi.withConsts combConsts` says of the comb's table. -/
theorem tbl_of_consts {st : Nat} {s : State} (h : ConstsOk combConsts st s) :
    TBL (s.syms combSym) ∈ s.rd ∧ (s.syms combSym).toNat % 8 = 0 ∧ (s.syms combSym).toNat + 41472 ≤ 2 ^ 64 ∧
      (∀ q < 27 * 192, s.mem.readW (s.syms combSym + BitVec.ofNat 64 (8 * q)) 64 = tblWord q) ∧
      (∀ r ∈ s.wr, (TBL (s.syms combSym)).Disjoint r) ∧
      ∀ r ∈ RISCV64.abi.reserved st s, (TBL (s.syms combSym)).Disjoint r :=
  tbl_of_consts' combWords_length (fun _ hq => combWords_getD hq) h

/-- The readable regions under `abi.withConsts [(combSym, ws)]`: those without it, then the table. -/
theorem rd_of_consts' {st : Nat} {s : State} {ws : List (BitVec 64)} {L : List Region}
    (hl : ws.length = 27 * 192) (h : ConstsOk [(combSym, ws)] st s)
    (hL : s.rd.take (s.rd.length - 1) = L) : s.rd = L ++ [TBL (s.syms combSym)] := by
  have h1 := h.1
  simp only [List.length_singleton, constRegs, Abi.constRegions, List.map_cons, List.map_nil, hl] at h1
  calc s.rd = s.rd.take (s.rd.length - 1) ++ s.rd.drop (s.rd.length - 1) := (List.take_append_drop _ _).symm
    _ = L ++ [TBL (s.syms combSym)] := by rw [hL, h1]

theorem rd_of_consts {st : Nat} {s : State} {L : List Region} (h : ConstsOk combConsts st s)
    (hL : s.rd.take (s.rd.length - 1) = L) : s.rd = L ++ [TBL (s.syms combSym)] :=
  rd_of_consts' combWords_length h hL

/-- `BasePre` on entry to a call of `vg_ed25519_scalar_base`. -/
theorem basePre_call {t : State} {o p w T : Addr} (h0 : t.gpr .a0 = o) (h1 : t.gpr .a1 = p)
    (h2 : t.gpr .a2 = w) (hsy : t.syms combSym = T) (al : w.toNat % 8 = 0)
    (oW : (⟨o, 32⟩ : Region).Disjoint ⟨w, 8192⟩) (pW : (⟨p, 32⟩ : Region).Disjoint ⟨w, 8192⟩)
    (tal : T.toNat % 8 = 0) (tfit : T.toNat + 41472 ≤ 2 ^ 64)
    (words : ∀ q < 27 * 192, t.mem.readW (T + BitVec.ofNat 64 (8 * q)) 64 = tblWord q)
    (tW : (TBL T).Disjoint ⟨w, 8192⟩) :
    BasePre (t.callEntry.withRegions [⟨p, 32⟩, TBL T] [⟨o, 32⟩, ⟨w, 8192⟩]) := by
  have e0 : (t.callEntry.withRegions [⟨p, 32⟩, TBL T] [⟨o, 32⟩, ⟨w, 8192⟩]).gpr .a0 = o := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), h0]
  have e1 : (t.callEntry.withRegions [⟨p, 32⟩, TBL T] [⟨o, 32⟩, ⟨w, 8192⟩]).gpr .a1 = p := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), h1]
  have e2 : (t.callEntry.withRegions [⟨p, 32⟩, TBL T] [⟨o, 32⟩, ⟨w, 8192⟩]).gpr .a2 = w := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), h2]
  have es : (t.callEntry.withRegions [⟨p, 32⟩, TBL T] [⟨o, 32⟩, ⟨w, 8192⟩]).syms combSym = T := hsy
  have em : (t.callEntry.withRegions [⟨p, 32⟩, TBL T] [⟨o, 32⟩, ⟨w, 8192⟩]).mem = t.mem := rfl
  exact ⟨by rw [e1, es]; rfl, by rw [e0, e2]; rfl, by rw [e2]; exact al, by rw [e0, e2]; exact oW,
    by rw [e1, e2]; exact pW, by rw [es]; exact tal, by rw [es]; exact tfit,
    fun q hq => by rw [em, es]; exact words q hq, by rw [es, e2]; exact tW⟩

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

end VG.Proof.Ed25519.RISCV64

end

end

/-!
# Ed25519's base-point multiplication on RISC-V: the comb of 26 tables

What `combMultiply` computes, with x86-64's comb of 26 tables of 16 entries (`Proof/Ed25519/Comb26.lean`).

*The digits.* The digit of step `n` is the 5 bits from bit `pos n` of the scalar's copy at
`SCAL` (`digAt`); `combDigit` leaves the mask of its sign at `SGN`, the identity's flag at
`IDF`, and the masks of its magnitude in `maskReg 1 … 3` and at `MSK` (`combDigit_ok`), for
any bytes there. For the copy of a scalar `S`, with zero after it (`ScalOk`), the digit of
step `n ≤ 50` is `S`'s chunk `chunk n` (`digAt_eq`).

*The selection.* The entry of the digit's magnitude `a` of table `i`, or the identity's for
`a = 0`, into slots 4–6 (`combSelect_ok`), from table `tIdx n` of step `n`: the step after the
last reads the static's 27th table, of zeros (`tIdx_fact`).

*The step.* The second half of the addition and the next step's selection are independent
(`addSelect_indep`, by evaluating their footprints), so the woven block runs as the second
half and then the selection (`Interleave.weave_tab`). After step 24 it doubles five times
(`combDbls_ok`). The accumulator holds `accV S n` times `B` after `n` steps, and `accV S 51 =
S` modulo the group's order (`accV_51`, from `Comb26.combValS_sum`).
-/

@[expose] public section

namespace VG.Proof.Ed25519.RISCV64

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ed25519 VG.Impl.Ed25519.RISCV64 VG.Proof.X25519.RISCV64
open VG.Proof.X25519 (sel)

/-! ## Instructions -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem wp_xori {d n : Reg} {imm : Int} (h : imm12 imm)
    (k : ∀ s', Upd s s' d (s.gpr n ^^^ BitVec.ofInt 64 imm) → WP isa (.block is) s' Q) :
    WP isa (.block (.logicImm .xor d n imm :: is)) s Q :=
  WP.cons (exec_logicImm h) (k _ (Upd.write _ _ _))

theorem wp_addi' {d n : Reg} {imm : Int} (h : imm12 imm)
    (k : ∀ s', Upd s s' d (s.gpr n + BitVec.ofInt 64 imm) → WP isa (.block is) s' Q) :
    WP isa (.block (.addi d n imm :: is)) s Q :=
  WP.cons (exec_addi h) (k _ (Upd.write _ _ _))

theorem wp_li0 {d : Reg} (k : ∀ s', Upd s s' d 0 → WP isa (.block is) s' Q) :
    WP isa (.block (.li d 0 :: is)) s Q :=
  WP.cons (exec_li (by decide)) (k _ (Upd.write _ _ _))

theorem wp_lla {d : Reg} {name : String}
    (k : ∀ s', Upd s s' d (s.syms name) → s'.syms = s.syms → WP isa (.block is) s' Q) :
    WP isa (.block (.lla d name :: is)) s Q :=
  WP.cons exec_lla (k _ (Upd.write _ _ _) rfl)

end

/-! ## The regions of the working space -/

/-- The sign's mask. -/
abbrev SGNR (b : Addr) : Region := ⟨b + BitVec.ofNat 64 SGN, 8⟩

/-- The identity's flag. -/
abbrev IDFR (b : Addr) : Region := ⟨b + BitVec.ofNat 64 IDF, 8⟩

/-- The masks of the magnitudes `4 … 16`. -/
abbrev MSKR (b : Addr) : Region := ⟨b + BitVec.ofNat 64 MSK, 104⟩

/-- The identity's flag and the masks. -/
abbrev digR (b : Addr) : Region := ⟨b + BitVec.ofNat 64 IDF, 112⟩

/-- The eight zero bytes after the scalar's copy. -/
abbrev padR (b : Addr) : Region := ⟨b + BitVec.ofNat 64 (SCAL + 32), 8⟩

/-- Where the comb keeps its return address. -/
abbrev RAR (b : Addr) : Region := ⟨b + BitVec.ofNat 64 RA, 8⟩

/-- The scalar's copy. -/
abbrev scalR (b : Addr) : Region := ⟨b + BitVec.ofNat 64 SCAL, 32⟩

/-- The scalar's copy in the working space at `b`. -/
abbrev scalAt (b : Addr) : Addr := b + BitVec.ofNat 64 SCAL

/-- What a step writes: the sign's mask, the identity's flag and the masks, and the field area. -/
abbrev stepW (b : Addr) : List Region := [SGNR b, digR b, FA b]

/-- What the comb's body writes: a step's regions and the zero after the scalar's copy. -/
abbrev bodyW (b : Addr) : List Region := padR b :: stepW b

/-- The bytes `[d, d + n)` of the working space, apart from what a step writes. -/
theorem stepW_apart (b : Addr) {d n : Nat} (h1 : d + n ≤ 56 ∨ 1024 ≤ d) (h2 : d + n ≤ 1200 ∨ 1312 ≤ d)
    (hn : d + n ≤ 8192) : ∀ r ∈ stepW b, (⟨b + BitVec.ofNat 64 d, n⟩ : Region).Disjoint r := by
  have hS : SGN = 56 := rfl
  have hI : IDF = 1200 := rfl
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Offset.disjoint _ (by omega_using [h1, hS]) (by omega_using [hn]) (by omega_using [hS])
  · exact Offset.disjoint _ (by omega_using [h2, hI]) (by omega_using [hn]) (by omega_using [hI])
  · exact Offset.disjoint _ (by omega_using [h1]) (by omega_using [hn]) (by omega_using [])

/-- The bytes `[d, d + n)` of the working space, apart from what the body writes. -/
theorem bodyW_apart (b : Addr) {d n : Nat} (h1 : d + n ≤ 56 ∨ 1024 ≤ d) (h2 : d + n ≤ 1200 ∨ 1312 ≤ d)
    (h3 : d + n ≤ 1184 ∨ 1192 ≤ d) (hn : d + n ≤ 8192) :
    ∀ r ∈ bodyW b, (⟨b + BitVec.ofNat 64 d, n⟩ : Region).Disjoint r := by
  have hS : SCAL = 1152 := rfl
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact Offset.disjoint _ (by omega_using [h3, hS]) (by omega_using [hn]) (by omega_using [hS])
  · exact stepW_apart b h1 h2 hn r hr

theorem sub_ws {b : Addr} {d n : Nat} (h : d + n ≤ 8192) :
    Region.Sub ⟨b + BitVec.ofNat 64 d, n⟩ ⟨b, 8192⟩ := Offset.sub_base _ h

theorem stepW_ws {b : Addr} {m m' : Mem} (hf : Frame (stepW b) m m') : Frame [⟨b, 8192⟩] m m' :=
  hf.sub fun r hr => ⟨_, List.mem_singleton_self _, by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact Offset.sub_base _ (by decide)⟩

theorem bodyW_ws {b : Addr} {m m' : Mem} (hf : Frame (bodyW b) m m') : Frame [⟨b, 8192⟩] m m' :=
  hf.sub fun r hr => ⟨_, List.mem_singleton_self _, by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact Offset.sub_base _ (by decide)⟩

/-- A doubleword apart from a frame's regions keeps its value. -/
theorem rdw_keep {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {b : Addr} {d : Nat}
    (hd : ∀ r ∈ rs, (⟨b + BitVec.ofNat 64 d, 8⟩ : Region).Disjoint r) :
    m'.readW (b + BitVec.ofNat 64 d) 64 = m.readW (b + BitVec.ofNat 64 d) 64 :=
  hf.readW (Region.contains_self _ _) hd (by decide)

/-- A write of a doubleword at `b + d`, inside `r`. -/
theorem frame_write {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {r : Region} (hr : r ∈ rs)
    {b : Addr} {d : Nat} (v : BitVec 64) (hc : r.Contains (b + BitVec.ofNat 64 d) 8) :
    Frame rs m (m'.writeW (b + BitVec.ofNat 64 d) v) := hf.writeW hr v hc

/-! ## The digits -/

/-- Byte `d` of the working space at `b`, as a number. -/
def byteAt (m : Mem) (b : Addr) (d : Nat) : Nat := (m (b + BitVec.ofNat 64 d)).toNat

/-- The first bit of the digit of step `n` in the scalar's copy: `10 n + 5`, less 255 from step
25. -/
def pos (n : Nat) : Nat := 10 * n + 5 - 255 * ((n + 7) / 32)

/-- The digit of step `n`, as `combDigit` reads it: the five bits from bit `pos n` of the copy,
from its two bytes there. -/
def digAt (m : Mem) (b : Addr) (n : Nat) : Nat :=
  (byteAt m b (SCAL + pos n / 8) + 256 * byteAt m b (SCAL + pos n / 8 + 1)) / 2 ^ (pos n % 8) % 32

theorem digAt_lt (m : Mem) (b : Addr) (n : Nat) : digAt m b n < 32 := Nat.mod_lt _ (by decide)

/-- All ones for `true`, zero for `false`. -/
def maskB (b : Bool) : BitVec 64 := if b then BitVec.allOnes 64 else 0

theorem maskB_eq (b : Bool) : maskB b = 0 - BitVec.ofNat 64 b.toNat := by cases b <;> decide

theorem mag_le {v : Nat} (hv : v < 32) : Comb26.mag v ≤ 16 := by
  unfold Comb26.mag; split <;> omega_arith

private theorem pos_fact : ∀ n ≤ 51,
    (BitVec.ofNat 64 n <<< 3 + BitVec.ofNat 64 n + BitVec.ofNat 64 n + BitVec.ofNat 64 5) -
        ((BitVec.ofNat 64 n + BitVec.ofNat 64 7) >>> 5) * BitVec.ofNat 64 255 = BitVec.ofNat 64 (pos n) ∧
      BitVec.ofNat 64 (pos n) >>> 3 = BitVec.ofNat 64 (pos n / 8) ∧
      (BitVec.ofNat 64 (pos n) &&& BitVec.ofInt 64 7).toNat % 64 = pos n % 8 ∧ pos n / 8 ≤ 32 := by
  decide

private theorem mask_fact : ∀ a ≤ 16, ∀ k < 16,
    (0 : BitVec 64) - (((BitVec.ofNat 64 a ^^^ BitVec.ofInt 64 ((k + 1 : Nat) : Int)) +
      BitVec.ofInt 64 (-1)) >>> 63) = maskB (decide (a = k + 1)) := by decide

private theorem sign_fact : ∀ v < 32,
    (0 : BitVec 64) - ((BitVec.ofNat 64 v - BitVec.ofNat 64 16) >>> 63) = maskB (decide (v < 16)) ∧
      ((BitVec.ofNat 64 v - BitVec.ofNat 64 16) ^^^ maskB (decide (v < 16))) - maskB (decide (v < 16)) =
        BitVec.ofNat 64 (Comb26.mag v) := by decide

private theorem identity_fact : ∀ a ≤ 16,
    (if (0 : BitVec 64) < BitVec.ofNat 64 a then (1 : BitVec 64) else 0) ^^^ BitVec.ofInt 64 1 =
      BitVec.ofNat 64 (if a = 0 then 1 else 0) := by decide

/-- The 16 bits of two bytes shifted right by `r`, five bits of them. -/
theorem word_dig (x y : BitVec 8) (r : Nat) :
    ((x.setWidth 64 ||| y.setWidth 64 <<< 8) >>> r) &&& BitVec.ofInt 64 31 =
      BitVec.ofNat 64 ((x.toNat + 256 * y.toNat) / 2 ^ r % 32) := by
  have hx := x.isLt
  have hy := y.isLt
  have e : (x.setWidth 64 ||| y.setWidth 64 <<< 8).toNat = x.toNat + 256 * y.toNat := by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (show x.toNat < 2 ^ 64 by omega_using [hx]),
      Nat.mod_eq_of_lt (show y.toNat < 2 ^ 64 by omega_using [hy]), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (show y.toNat * 2 ^ 8 < 2 ^ 64 by omega_using [hy]), Nat.or_comm, ← Nat.shiftLeft_eq,
      ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq]
    omega_using []
  have h31 : (BitVec.ofInt 64 31).toNat = 2 ^ 5 - 1 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, e, Nat.shiftRight_eq_div_pow, h31,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))]

/-- The registers of the masks of the magnitudes `1 … 3`. -/
abbrev maskRegs : List Reg := [.s0, .s5, .s6]

private theorem maskReg_fact : ∀ k < 3,
    maskReg (k + 1) ∈ [Reg.s0, .s5, .s6, .t1] ∧ maskReg (k + 1) ≠ .a0 ∧ maskReg (k + 1) ≠ .a4 ∧
      maskReg (k + 1) ≠ .a3 ∧ maskReg (k + 1) ≠ .t1 ∧ maskReg (k + 1) ∈ maskRegs := by decide

private theorem maskReg_ne : ∀ k < 3, ∀ k' < 3, k' ≠ k → maskReg (k' + 1) ≠ maskReg (k + 1) := by
  decide

/-- The masks of the magnitudes, from the magnitude `a` in `a4` and zero in `a0`. -/
structure MaskInv (b : Addr) (s₀ : State) (a : Nat) (k : Nat) (s : State) : Prop where
  rest : Rest [.s0, .s5, .s6, .t1] s₀ s
  frame : Frame [MSKR b] s₀.mem s.mem
  regs : ∀ k' < 3, k' < k → s.gpr (maskReg (k' + 1)) = maskB (decide (a = k' + 1))
  mems : ∀ k', 3 ≤ k' → k' < k →
    s.mem.readW (b + BitVec.ofNat 64 (MSK + 8 * (k' - 3))) 64 = maskB (decide (a = k' + 1))

theorem combMasks_ok {b : Addr} {s₀ : State} (hc : Ctx b s₀) {a : Nat} (ha : a ≤ 16) (h0 : s₀.gpr .a0 = 0)
    (h4 : s₀.gpr .a4 = BitVec.ofNat 64 a) :
    WP isa (.block ((List.range 16).flatMap combMask)) s₀ (MaskInv b s₀ a 16) := by
  have hM : MSK = 1208 := rfl
  refine wp_range_flatMap (M := isa) (MaskInv b s₀ a) (fun k s hk h => ?_) 16 (Nat.le_refl _) s₀
    ⟨Rest.refl _ _, Frame.refl _ _, fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain g0 : s.gpr .a0 = 0 := (h.rest.gpr _ (by decide)).trans h0
  obtain g4 : s.gpr .a4 = BitVec.ofNat 64 a := (h.rest.gpr _ (by decide)).trans h4
  obtain cs : Ctx b s := hc.of_rest h.rest (by decide)
  obtain mf := mask_fact a ha k hk
  by_cases hk3 : k < 3
  · obtain e : combMask k = [.logicImm .xor (maskReg (k + 1)) .a4 (k + 1),
        .addi (maskReg (k + 1)) (maskReg (k + 1)) (-1), .shift .srl .d (maskReg (k + 1)) (maskReg (k + 1)) 63,
        .sub (maskReg (k + 1)) .a0 (maskReg (k + 1))] := by
      simp only [combMask, NR, hk3, ite_true, List.append_nil]
    rw [e]
    obtain m := maskReg_fact k hk3
    refine wp_xori (by unfold imm12; omega_using [hk]) fun s₁ u₁ => wp_addi' (by decide) fun s₂ u₂ =>
      wp_srl (by decide) fun s₃ u₃ => wp_sub fun s₄ u₄ => WP.block_nil ?_
    refine ⟨h.rest.trans ((u₁.rest m.1).trans ((u₂.rest m.1).trans ((u₃.rest m.1).trans (u₄.rest m.1)))),
      by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]; exact h.frame, fun k' hk' hk'k => ?_,
      fun k' h3 hk'k => absurd hk'k (by omega_using [h3, hk3])⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk'k with hlt | rfl
    · obtain ne := maskReg_ne k hk3 k' hk' (by omega_using [hlt])
      rw [u₄.other _ ne, u₃.other _ ne, u₂.other _ ne, u₁.other _ ne]
      exact h.regs k' hk' hlt
    · rw [u₄.gpr, u₃.other _ m.2.1.symm, u₂.other _ m.2.1.symm, u₁.other _ m.2.1.symm, g0, u₃.gpr,
        u₂.gpr, u₁.gpr, g4]
      exact mf
  · obtain e : combMask k = [.logicImm .xor .t1 .a4 (k + 1), .addi .t1 .t1 (-1), .shift .srl .d .t1 .t1 63,
        .sub .t1 .a0 .t1, .store .d .t1 .a3 (MSK + 8 * (k - 3))] := by
      simp only [combMask, NR, hk3, ite_false, List.cons_append, List.nil_append]
    rw [e]
    refine wp_xori (by unfold imm12; omega_using [hk]) fun s₁ u₁ => wp_addi' (by decide) fun s₂ u₂ =>
      wp_srl (by decide) fun s₃ u₃ => wp_sub fun s₄ u₄ => ?_
    obtain r4t : Rest [.t1] s s₄ :=
      (u₁.rest (by decide)).trans ((u₂.rest (by decide)).trans ((u₃.rest (by decide)).trans (u₄.rest (by decide))))
    obtain r4 : Rest [.s0, .s5, .s6, .t1] s s₄ := r4t.mono (by decide)
    obtain m4 : s₄.mem = s.mem := by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
    obtain v4 : s₄.gpr .t1 = maskB (decide (a = k + 1)) := by
      rw [u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), g0, u₃.gpr,
        u₂.gpr, u₁.gpr, g4]
      exact mf
    refine X448.RISCV64.R64.sd_ok (cs.of_rest r4 (by decide)) (d := MSK + 8 * (k - 3))
      (by omega_using [hk, hM]) (by omega_using [hM]) fun s₅ u₅ => WP.block_nil ?_
    refine ⟨h.rest.trans (r4.trans (u₅.rest _)), ?_, fun k' hk' hk'k => ?_, fun k' h3 hk'k => ?_⟩
    · rw [u₅.mem, m4]
      exact frame_write h.frame (List.mem_singleton_self _) _
        (Offset.contains b (by omega_using [hM, hk3]) (by omega_using [hM, hk]) (by omega_using [hM]))
    · obtain m := maskReg_fact k' hk'
      rw [u₅.gpr, r4t.gpr _ (fun hm => m.2.2.2.2.1 (List.mem_singleton.mp hm))]
      exact h.regs k' hk' (by omega_using [hk', hk3])
    · rw [u₅.mem, m4]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk'k with hlt | rfl
      · rw [Mem.readW_writeW_sep (Offset.sep b (d := MSK + 8 * (k' - 3)) (n := 8) (e := MSK + 8 * (k - 3)) (k := 8)
          (by omega_using [hlt, h3]) (by omega_using [hM, hk, hlt]) (by omega_using [hM, hk])) (by decide)]
        exact h.mems k' h3 hlt
      · rw [Mem.readW_writeW_self64, v4]

/-- The registers `combDigit` writes. -/
abbrev digitR : List Reg := [.a0, .a1, .a2, .a4, .a5, .t0, .t1, .s0, .s5, .s6]

theorem combDigit_ok {b : Addr} {s : State} (hc : Ctx8 b s) {n : Nat} (hn : n ≤ 51)
    (h1 : s.gpr .s1 = BitVec.ofNat 64 n) :
    WP isa (.block combDigit) s fun t =>
      Rest digitR s t ∧ Frame [SGNR b, digR b] s.mem t.mem ∧
      t.mem.readW (b + BitVec.ofNat 64 SGN) 64 = maskB (decide (digAt s.mem b n < 16)) ∧
      t.mem.readW (b + BitVec.ofNat 64 IDF) 64 =
        BitVec.ofNat 64 (if Comb26.mag (digAt s.mem b n) = 0 then 1 else 0) ∧
      (∀ k < 3, t.gpr (maskReg (k + 1)) = maskB (decide (Comb26.mag (digAt s.mem b n) = k + 1))) ∧
      ∀ k, 3 ≤ k → k < 16 →
        t.mem.readW (b + BitVec.ofNat 64 (MSK + 8 * (k - 3))) 64 =
          maskB (decide (Comb26.mag (digAt s.mem b n) = k + 1)) := by
  obtain ⟨pf1, pf2, pf3, pf4⟩ := pos_fact n hn
  have hS : SCAL = 1152 := rfl
  unfold combDigit
  rw [WP.block_append_iff]
  refine wp_addi (imm := 7) (by decide) fun s₁ u₁ => wp_srl (by decide) fun s₂ u₂ =>
    wp_li (imm := 255) (by decide) fun s₃ u₃ => wp_mul fun s₄ u₄ => wp_sll (by decide) fun s₅ u₅ =>
    wp_add fun s₆ u₆ => wp_add fun s₇ u₇ => wp_addi (imm := 5) (by decide) fun s₈ u₈ => wp_sub fun s₉ u₉ =>
    wp_srl (by decide) fun s₁₀ u₁₀ => wp_add fun s₁₁ u₁₁ => ?_
  obtain g4 : s₄.gpr .s1 = BitVec.ofNat 64 n := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), h1]
  obtain g5 : s₅.gpr .s1 = BitVec.ofNat 64 n := by rw [u₅.other _ (by decide), g4]
  obtain g6 : s₆.gpr .s1 = BitVec.ofNat 64 n := by rw [u₆.other _ (by decide), g5]
  obtain v4 : s₄.gpr .a2 = ((BitVec.ofNat 64 n + BitVec.ofNat 64 7) >>> 5) * BitVec.ofNat 64 255 := by
    rw [u₄.gpr, u₃.gpr, u₃.other .a2 (by decide), u₂.gpr, u₁.gpr, h1]
  obtain v9 : s₉.gpr .t0 = BitVec.ofNat 64 (pos n) := by
    rw [u₉.gpr, u₈.gpr, u₇.gpr, u₆.gpr, u₅.gpr, u₈.other .a2 (by decide), u₇.other .a2 (by decide),
      u₆.other .a2 (by decide), u₅.other .a2 (by decide), v4, g6, g5, g4]
    exact pf1
  obtain r11 : Rest [.a1, .a2, .a5, .t0] s s₁₁ :=
    (u₁.rest (by decide)).trans ((u₂.rest (by decide)).trans ((u₃.rest (by decide)).trans
      ((u₄.rest (by decide)).trans ((u₅.rest (by decide)).trans ((u₆.rest (by decide)).trans
      ((u₇.rest (by decide)).trans ((u₈.rest (by decide)).trans ((u₉.rest (by decide)).trans
      ((u₁₀.rest (by decide)).trans (u₁₁.rest (by decide)))))))))))
  obtain m11 : s₁₁.mem = s.mem := by
    rw [u₁₁.mem, u₁₀.mem, u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  obtain v11 : s₁₁.gpr .a1 = b + BitVec.ofNat 64 (pos n / 8) := by
    rw [u₁₁.gpr, u₁₀.gpr, u₁₀.other .a3 (by decide), v9, pf2, u₉.other .a3 (by decide), u₈.other .a3 (by decide),
      u₇.other .a3 (by decide), u₆.other .a3 (by decide), u₅.other .a3 (by decide), u₄.other .a3 (by decide),
      u₃.other .a3 (by decide), u₂.other .a3 (by decide), u₁.other .a3 (by decide), hc.a3]
  obtain c11 : Ctx8 b s₁₁ := hc.of_rest r11 (by decide)
  refine wp_lbu (a := b + BitVec.ofNat 64 (SCAL + pos n / 8)) (by decide)
    (by rw [v11, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (pos n / 8)), ← BitVec.ofNat_add])
    (c11.inR (by omega_using [pf4, hS])) fun s₁₂ u₁₂ => ?_
  obtain c12 : Ctx8 b s₁₂ := c11.of_rest (u₁₂.rest (ws := [.a2]) (by decide)) (by decide)
  refine wp_lbu (a := b + BitVec.ofNat 64 (SCAL + pos n / 8 + 1)) (by decide)
    (by rw [u₁₂.other _ (by decide), v11, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (pos n / 8)),
      ← BitVec.ofNat_add, Nat.add_right_comm])
    (c12.inR (by omega_using [pf4, hS])) fun s₁₃ u₁₃ => ?_
  refine wp_sll (by decide) fun s₁₄ u₁₄ => wp_or fun s₁₅ u₁₅ => wp_andi' (by decide) fun s₁₆ u₁₆ =>
    wp_srlr fun s₁₇ u₁₇ => wp_andi' (by decide) fun s₁₈ u₁₈ => ?_
  obtain v15 : s₁₅.gpr .a2 = (s.mem (b + BitVec.ofNat 64 (SCAL + pos n / 8))).setWidth 64 |||
      (s.mem (b + BitVec.ofNat 64 (SCAL + pos n / 8 + 1))).setWidth 64 <<< 8 := by
    rw [u₁₅.gpr, u₁₄.gpr, u₁₄.other .a2 (by decide), u₁₃.gpr, u₁₃.other .a2 (by decide), u₁₂.gpr, u₁₂.mem, m11]
  obtain v16 : s₁₆.gpr .t0 = BitVec.ofNat 64 (pos n) &&& BitVec.ofInt 64 7 := by
    rw [u₁₆.gpr, u₁₅.other _ (by decide), u₁₄.other _ (by decide), u₁₃.other _ (by decide),
      u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.other _ (by decide), v9]
  obtain v18 : s₁₈.gpr .a4 = BitVec.ofNat 64 (digAt s.mem b n) := by
    rw [u₁₈.gpr, u₁₇.gpr, u₁₆.other .a2 (by decide), v15, v16, pf3, word_dig]
    rfl
  obtain r18 : Rest [.a1, .a2, .a4, .a5, .t0] s s₁₈ :=
    (r11.mono (by decide)).trans ((u₁₂.rest (by decide)).trans ((u₁₃.rest (by decide)).trans
      ((u₁₄.rest (by decide)).trans ((u₁₅.rest (by decide)).trans ((u₁₆.rest (by decide)).trans
      ((u₁₇.rest (by decide)).trans (u₁₈.rest (by decide))))))))
  obtain m18 : s₁₈.mem = s.mem := by
    rw [u₁₈.mem, u₁₇.mem, u₁₆.mem, u₁₅.mem, u₁₄.mem, u₁₃.mem, u₁₂.mem, m11]
  obtain v_lt := digAt_lt s.mem b n
  obtain sf := sign_fact _ v_lt
  refine wp_li0 fun s₁₉ u₁₉ => wp_subi (imm := 16) (by decide) fun s₂₀ u₂₀ => wp_srl (by decide) fun s₂₁ u₂₁ =>
    wp_sub fun s₂₂ u₂₂ => ?_
  obtain g22 : s₂₂.gpr .a5 = maskB (decide (digAt s.mem b n < 16)) := by
    rw [u₂₂.gpr, u₂₁.other .a0 (by decide), u₂₀.other .a0 (by decide), u₁₉.gpr, u₂₁.gpr, u₂₀.gpr,
      u₁₉.other .a4 (by decide), v18]
    exact sf.1
  obtain r22 : Rest [.a0, .a1, .a2, .a4, .a5, .t0] s s₂₂ :=
    (r18.mono (by decide)).trans ((u₁₉.rest (by decide)).trans ((u₂₀.rest (by decide)).trans
      ((u₂₁.rest (by decide)).trans (u₂₂.rest (by decide)))))
  obtain m22 : s₂₂.mem = s.mem := by rw [u₂₂.mem, u₂₁.mem, u₂₀.mem, u₁₉.mem, m18]
  obtain c22 : Ctx8 b s₂₂ := hc.of_rest r22 (by decide)
  refine X448.RISCV64.R64.sd_ok c22.ctx (d := SGN) (by decide) (by decide) fun s₂₃ u₂₃ =>
    wp_xor fun s₂₄ u₂₄ => wp_sub fun s₂₅ u₂₅ => wp_sltu fun s₂₆ u₂₆ => wp_xori (by decide) fun s₂₇ u₂₇ => ?_
  obtain g25 : s₂₅.gpr .a4 = BitVec.ofNat 64 (Comb26.mag (digAt s.mem b n)) := by
    rw [u₂₅.gpr, u₂₄.gpr, u₂₄.other .a5 (by decide), u₂₃.gpr, g22, u₂₂.other .a4 (by decide),
      u₂₁.other .a4 (by decide), u₂₀.gpr, u₁₉.other .a4 (by decide), v18]
    exact sf.2
  obtain g25a : s₂₅.gpr .a0 = 0 := by
    rw [u₂₅.other _ (by decide), u₂₄.other _ (by decide), u₂₃.gpr, u₂₂.other _ (by decide),
      u₂₁.other _ (by decide), u₂₀.other _ (by decide), u₁₉.gpr]
  obtain r27 : Rest [.a0, .a1, .a2, .a4, .a5, .t0, .t1] s s₂₇ :=
    (r22.mono (by decide)).trans ((u₂₃.rest _).trans ((u₂₄.rest (by decide)).trans
      ((u₂₅.rest (by decide)).trans ((u₂₆.rest (by decide)).trans (u₂₇.rest (by decide))))))
  obtain g27 : s₂₇.gpr .t1 = BitVec.ofNat 64 (if Comb26.mag (digAt s.mem b n) = 0 then 1 else 0) := by
    rw [u₂₇.gpr, u₂₆.gpr, g25a, g25]
    exact identity_fact _ (mag_le v_lt)
  obtain m27 : s₂₇.mem = s₂₃.mem := by rw [u₂₇.mem, u₂₆.mem, u₂₅.mem, u₂₄.mem]
  obtain c27 : Ctx8 b s₂₇ := hc.of_rest r27 (by decide)
  refine X448.RISCV64.R64.sd_ok c27.ctx (d := IDF) (by decide) (by decide) fun s₂₈ u₂₈ => ?_
  obtain g28a : s₂₈.gpr .a0 = 0 := by
    rw [u₂₈.gpr, u₂₇.other _ (by decide), u₂₆.other _ (by decide), g25a]
  obtain g28 : s₂₈.gpr .a4 = BitVec.ofNat 64 (Comb26.mag (digAt s.mem b n)) := by
    rw [u₂₈.gpr, u₂₇.other _ (by decide), u₂₆.other _ (by decide), g25]
  obtain r28 : Rest [.a0, .a1, .a2, .a4, .a5, .t0, .t1] s s₂₈ := r27.trans (u₂₈.rest _)
  obtain c28 : Ctx8 b s₂₈ := hc.of_rest r28 (by decide)
  refine WP.block_nil (WP.mono (combMasks_ok c28.ctx (mag_le v_lt) g28a g28) fun t h => ?_)
  obtain f23 : Frame [IDFR b, MSKR b] s₂₃.mem t.mem := by
    refine Frame.trans ?_ (h.frame.mono (by simp))
    rw [u₂₈.mem, m27]
    exact frame_write (Frame.refl _ _) (by simp) _ (Region.contains_self _ _)
  obtain sgn23 : s₂₃.mem.readW (b + BitVec.ofNat 64 SGN) 64 = maskB (decide (digAt s.mem b n < 16)) := by
    rw [u₂₃.mem, Mem.readW_writeW_self64, g22]
  refine ⟨(r28.mono (by decide)).trans (h.rest.mono (by decide)), ?_, ?_, ?_,
    fun k hk => h.regs k hk (by omega_using [hk]), fun k h3 hk => h.mems k h3 hk⟩
  · rw [u₂₃.mem, m22] at f23
    refine Frame.trans ?_ (f23.sub fun r hr => ⟨digR b, by simp, ?_⟩)
    · exact frame_write (Frame.refl _ _) (by simp) _ (Region.contains_self _ _)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Offset.sub b (by decide) (by decide)
      · exact Offset.sub b (by decide) (by decide)
  · rw [rdw_keep f23 (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Offset.disjoint _ (by decide) (by decide) (by decide)
      · exact Offset.disjoint _ (by decide) (by decide) (by decide)), sgn23]
  · rw [rdw_keep h.frame (by
      simp only [List.mem_singleton, forall_eq]; exact Offset.disjoint _ (by decide) (by decide) (by decide)),
      u₂₈.mem, Mem.readW_writeW_self64, g27]

/-! ## The scalar's copy -/

/-- The copy of the scalar `S` at `SCAL`, with zero after it. -/
def ScalOk (m : Mem) (b : Addr) (S : Nat) : Prop := ∀ i ≤ 32, byteAt m b (SCAL + i) = S / 256 ^ i % 256

/-- The copy and the zero after it, apart from a frame's regions, keep their bytes. -/
theorem ScalOk.of_frame {rs : List Region} {m m' : Mem} {b : Addr} {S : Nat} (h : ScalOk m b S)
    (hf : Frame rs m m') (hd : ∀ r ∈ rs, (⟨b + BitVec.ofNat 64 SCAL, 40⟩ : Region).Disjoint r) : ScalOk m' b S :=
  fun i hi => by
    rw [← h i hi]
    unfold byteAt
    obtain e := hf.bytes hd (by show (40 : Nat) ≤ 2 ^ 64; decide) (i := i) (show i < 40 by omega_using [hi])
    rw [Offset.add_add] at e
    rw [e]

/-- Step `n`'s chunk of the scalar: `2 n + 1` for `n < 25`, then `2 (n - 25)`. -/
def chunk (n : Nat) : Nat := if n < 25 then 2 * n + 1 else 2 * (n - 25)

private theorem pos_chunk : ∀ n ≤ 50, pos n = 5 * chunk n := by decide

private theorem mod16_div (x r : Nat) (hr : r < 8) : x % 65536 / 2 ^ r % 32 = x / 2 ^ r % 32 := by
  obtain h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega_using [hr]
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow] <;> omega_using []

/-- The digit of step `n ≤ 50` from the copy of `S` is `S`'s chunk `chunk n`. -/
theorem digAt_eq {m : Mem} {b : Addr} {S : Nat} (h : ScalOk m b S) {n : Nat} (hn : n ≤ 50) :
    digAt m b n = Comb26.nib S (chunk n) := by
  obtain pc := pos_chunk n hn
  obtain hk : pos n / 8 ≤ 31 := by rw [pc]; unfold chunk; split <;> omega_arith
  obtain h0 := h (pos n / 8) (by omega_using [hk])
  obtain h1 := h (pos n / 8 + 1) (by omega_using [hk])
  rw [← Nat.add_assoc] at h1
  unfold digAt Comb26.nib
  rw [h0, h1, pow_succ, ← Nat.div_div_eq_div_mul]
  obtain e1 : ∀ x : Nat, x % 256 + 256 * (x / 256 % 256) = x % 65536 := fun x => by omega_using []
  rw [e1, mod16_div _ _ (Nat.mod_lt _ (by decide)), Nat.div_div_eq_div_mul,
    show (256 : Nat) = 2 ^ 8 from rfl, ← pow_mul, ← pow_add, Nat.div_add_mod, show (32 : Nat) = 2 ^ 5 from rfl,
    ← pow_mul, ← pc]

/-- The copy's bytes are those of the number they encode. -/
theorem byteAt_decode (m : Mem) (b : Addr) {i : Nat} (hi : i < 32) :
    byteAt m b (SCAL + i) = Spec.Ed25519.decodeLE (Spec.Ed25519.bytesAt m (scalAt b) 32) / 256 ^ i % 256 := by
  rw [Proof.Ed25519.decodeLE_byte, byteAt, ← Offset.add_add]
  simp [Spec.Ed25519.bytesAt, List.getD_eq_getElem?_getD, hi]

/-- The top bit of the copy's byte 31 is the scalar's bit 255. -/
theorem topBit_byte {m : Mem} {b : Addr} {S : Nat} (h : ScalOk m b S) :
    byteAt m b (SCAL + 31) / 128 = (Comb26.topBit S).toNat := by
  rw [h 31 (by decide)]
  obtain e : ∀ x : Nat, x % 256 / 128 = x / 128 % 2 := fun x => by omega_using []
  rw [e, Nat.div_div_eq_div_mul, show (256 : Nat) ^ 31 * 128 = 2 ^ 255 from rfl]
  unfold Comb26.topBit
  rcases Nat.mod_two_eq_zero_or_one (S / 2 ^ 255) with h2 | h2 <;> rw [h2] <;> rfl

/-! ## The selection -/

/-- The comb's tables at `T` in `s`: aligned, not wrapping around, readable, and their
doublewords. -/
structure TblAt (s : State) (T : Addr) : Prop where
  al : T.toNat % 8 = 0
  fit : T.toNat + 41472 ≤ 2 ^ 64
  rd : InRegions (s.rd ++ s.wr) T 41472
  words : ∀ q < 27 * 192, s.mem.readW (T + BitVec.ofNat 64 (8 * q)) 64 = tblWord q

theorem TblAt.of_frame {s t : State} {T : Addr} {L : List Region} (h : TblAt s T)
    (hr : t.rd ++ t.wr = s.rd ++ s.wr) (hf : Frame L s.mem t.mem) (hd : ∀ r ∈ L, (TBL T).Disjoint r) :
    TblAt t T :=
  ⟨h.al, h.fit, hr ▸ h.rd, fun q hq => by
    rw [← h.words q hq]
    exact hf.readW (r := TBL T) (Offset.contains_base T (by omega_using [hq]) (by omega_using [hq])) hd (by decide)⟩

/-- Doubleword `j` of coordinate `c` of the identity's `[1, 1, 0]`. -/
def idDw (c j : Nat) : Nat := if c < 2 ∧ j = 0 then 1 else 0

/-- Doubleword `j` of coordinate `c` of entry `m + 1` of table `i` of the static, the table of
zeros' for `i = 26`. -/
def tblDw (i m c j : Nat) : Nat := (tblWord (192 * i + 12 * m + 4 * c + j)).toNat

theorem tblDw_word (i m c j : Nat) :
    BitVec.ofNat 64 (tblDw i m c j) = tblWord (192 * i + 12 * m + 4 * c + j) :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, tblDw, Nat.mod_eq_of_lt (BitVec.isLt _)])

theorem tblDw_eq {i m c j : Nat} (hi : i < 26) (hm : m < 16) (hc : c < 3) (hj : j < 4) :
    tblDw i m c j = combDw i m c j := by
  obtain hq : 192 * i + 12 * m + 4 * c + j < 26 * 192 := by omega_using [hi, hm, hc, hj]
  rw [tblDw, tblWord, ite_eq_left hq, combWord, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by unfold combDw; exact Nat.mod_lt _ (by decide))]
  congr 1 <;> omega_arith

/-- Doubleword `j` of coordinate `c` the selection leaves for the magnitude `a` from table `i`:
the identity's for `a = 0`, entry `a`'s for `a ≤ 16`, and zero above. -/
def selV (i a c j : Nat) : Nat := if a = 0 then idDw c j else if a ≤ 16 then tblDw i (a - 1) c j else 0

theorem selV_lt (i a c j : Nat) : selV i a c j < 2 ^ 64 := by
  unfold selV idDw
  split
  · split <;> decide
  · split
    · exact BitVec.isLt _
    · decide

/-- Doubleword `j` of coordinate `c` of entry `a ≤ 16` of table `i`, the identity's for `a = 0`. -/
def selDw (i a c j : Nat) : Nat := (combCoord (Comb26.combCached i a) c).val / 2 ^ (64 * j) % 2 ^ 64

private theorem selDw_zero_fact : ∀ c < 3, ∀ j < 4,
    (combCoord ⟨1, 1, 0, 2⟩ c).val / 2 ^ (64 * j) % 2 ^ 64 = idDw c j := by
  decide

theorem selV_eq {i a c j : Nat} (hi : i < 26) (ha : a ≤ 16) (hc : c < 3) (hj : j < 4) :
    selV i a c j = selDw i a c j := by
  unfold selV
  rcases Nat.eq_zero_or_pos a with rfl | apos
  · rw [ite_eq_left rfl, selDw]
    obtain e : Comb26.combCached i 0 = ⟨1, 1, 0, 2⟩ := by unfold Comb26.combCached; rfl
    rw [e]
    exact (selDw_zero_fact c hc j hj).symm
  · rw [ite_eq_right (by omega_using [apos]), ite_eq_left ha,
      tblDw_eq hi (by omega_using [ha, apos]) hc hj, combDw, selDw, show a - 1 + 1 = a by omega_using [apos]]

private theorem cand_fact (a m : Nat) (x w : BitVec 64) :
    x ||| (w &&& maskB (decide (a = m + 1))) = if a = m + 1 then x ||| w else x := by
  by_cases h : a = m + 1
  · rw [ite_eq_left h, maskB, ite_eq_left (decide_eq_true h), BitVec.and_allOnes]
  · rw [ite_eq_right h, maskB, ite_eq_right (by simp [h])]
    show x ||| (w &&& 0#64) = x
    rw [BitVec.and_zero, BitVec.or_zero]

private theorem maskReg_cases : ∀ k < 3, maskReg (k + 1) = .s0 ∨ maskReg (k + 1) = .s5 ∨ maskReg (k + 1) = .s6 := by
  decide

/-- The registers, flags, masks and table the selection reads. -/
structure SelCtx (b T : Addr) (i a : Nat) (s : State) : Prop where
  ctx : Ctx8 b s
  s2 : s.gpr .s2 = T + BitVec.ofNat 64 (1536 * i)
  regs : ∀ k < 3, s.gpr (maskReg (k + 1)) = maskB (decide (a = k + 1))
  mems : ∀ k, 3 ≤ k → k < 16 →
    s.mem.readW (b + BitVec.ofNat 64 (MSK + 8 * (k - 3))) 64 = maskB (decide (a = k + 1))
  idf : s.mem.readW (b + BitVec.ofNat 64 IDF) 64 = BitVec.ofNat 64 (if a = 0 then 1 else 0)
  tbl : TblAt s T
  apart : (TBL T).Disjoint ⟨b, 8192⟩

/-- Code that writes neither the registers nor the bytes the selection reads keeps its context. -/
theorem SelCtx.mono {b T : Addr} {i a : Nat} {s t : State} {R : List Reg} {L : List Region}
    (h : SelCtx b T i a s) (hr : Rest R s t) (hR : ∀ r ∈ [Reg.a3, .s2, .s0, .s5, .s6], r ∉ R)
    (hf : Frame L s.mem t.mem) (hL : ∀ r ∈ L, (digR b).Disjoint r ∧ Region.Sub r ⟨b, 8192⟩) :
    SelCtx b T i a t := by
  have hM : MSK = 1208 := rfl
  have hI : IDF = 1200 := rfl
  refine ⟨h.ctx.of_rest hr (hR _ (by simp)), (hr.gpr _ (hR _ (by simp))).trans h.s2, fun k hk => ?_,
    fun k h3 hk => ?_, ?_, h.tbl.of_frame (by rw [hr.rd, hr.wr]) hf fun r hr' => h.apart.sub_right (hL r hr').2,
    h.apart⟩
  · refine (hr.gpr _ ?_).trans (h.regs k hk)
    rcases maskReg_cases k hk with e | e | e <;> rw [e] <;> exact hR _ (by simp)
  · rw [rdw_keep hf fun r hr' => (hL r hr').1.sub_left (Offset.sub b (by omega_using [hM, hI]) (by omega_using [hM, hI, hk]))]
    exact h.mems k h3 hk
  · rw [rdw_keep hf fun r hr' => (hL r hr').1.sub_left (Offset.sub b (by decide) (by decide))]
    exact h.idf

theorem selectCand_ok {b T : Addr} {i a c j m : Nat} {s : State} (h : SelCtx b T i a s)
    (hi : i < 27) (hc : c < 3) (hj : j < 4) (hm : m < 16) :
    WP isa (.block (selectCand (96 * m + 32 * c + 8 * j) m)) s fun t =>
      t.gpr .a0 = s.gpr .a0 ||| (BitVec.ofNat 64 (tblDw i m c j) &&& maskB (decide (a = m + 1))) ∧
      Rest [.a0, .t1, .t2] s t ∧ t.mem = s.mem := by
  have hM : MSK = 1208 := rfl
  have fit := h.tbl.fit
  obtain q_lt : 192 * i + 12 * m + 4 * c + j < 27 * 192 := by omega_using [hi, hc, hj, hm]
  obtain e : 1536 * i + (96 * m + 32 * c + 8 * j) = 8 * (192 * i + 12 * m + 4 * c + j) := by omega_using []
  obtain ha : s.gpr .s2 + BitVec.ofNat 64 (96 * m + 32 * c + 8 * j) =
      T + BitVec.ofNat 64 (8 * (192 * i + 12 * m + 4 * c + j)) := by
    rw [h.s2, BitVec.add_assoc, ← BitVec.ofNat_add, e]
  obtain hv := h.tbl.words _ q_lt
  obtain lv : tblWord (192 * i + 12 * m + 4 * c + j) = BitVec.ofNat 64 (tblDw i m c j) :=
    (tblDw_word i m c j).symm
  obtain hal : (T + BitVec.ofNat 64 (8 * (192 * i + 12 * m + 4 * c + j))).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := h.tbl.al; omega_using [this]
  obtain hin := CallLay.inRegions_sub h.tbl.rd (off := 8 * (192 * i + 12 * m + 4 * c + j)) (l := 8)
    (by omega_using [hi, hc, hj, hm]) (by decide)
  by_cases hm3 : m < 3
  · obtain es : selectCand (96 * m + 32 * c + 8 * j) m = [.load .d .t1 .s2 (96 * m + 32 * c + 8 * j),
        .logic .and .t1 .t1 (maskReg (m + 1)), .logic .or .a0 .a0 .t1] := by
      simp only [selectCand, NR, hm3, ite_true, List.cons_append, List.nil_append]
    rw [es]
    obtain mm := h.regs m hm3
    obtain mf := maskReg_fact m hm3
    refine wp_ld (by omega_using [hc, hj, hm]) ha hal hin fun s₁ u₁ =>
      wp_and fun s₂ u₂ => wp_or fun s₃ u₃ => WP.block_nil ?_
    refine ⟨?_, (u₁.rest (by decide)).trans ((u₂.rest (by decide)).trans (u₃.rest (by decide))),
      by rw [u₃.mem, u₂.mem, u₁.mem]⟩
    rw [u₃.gpr, u₂.other .a0 (by decide), u₁.other .a0 (by decide), u₂.gpr, u₁.gpr, hv, lv,
      u₁.other _ mf.2.2.2.2.1, mm]
  · obtain es : selectCand (96 * m + 32 * c + 8 * j) m = [.load .d .t1 .s2 (96 * m + 32 * c + 8 * j),
        .load .d .t2 .a3 (MSK + 8 * (m - 3)), .logic .and .t1 .t1 .t2, .logic .or .a0 .a0 .t1] := by
      simp only [selectCand, NR, hm3, ite_false, List.cons_append, List.nil_append]
    rw [es]
    refine wp_ld (by omega_using [hc, hj, hm]) ha hal hin fun s₁ u₁ => ?_
    refine X448.RISCV64.R64.ld_ok (h.ctx.of_rest (u₁.rest (ws := [.t1]) (by decide)) (by decide)).ctx
      (d := MSK + 8 * (m - 3)) (by omega_using [hM, hm]) (by omega_using [hM]) fun s₂ u₂ =>
      wp_and fun s₃ u₃ => wp_or fun s₄ u₄ => WP.block_nil ?_
    refine ⟨?_, (u₁.rest (by decide)).trans ((u₂.rest (by decide)).trans ((u₃.rest (by decide)).trans
      (u₄.rest (by decide)))), by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]⟩
    rw [u₄.gpr, u₃.other .a0 (by decide), u₂.other .a0 (by decide), u₁.other .a0 (by decide), u₃.gpr,
      u₂.gpr, u₂.other .t1 (by decide), u₁.gpr, u₁.mem, hv, lv, h.mems m (by omega_using [hm3]) hm]

theorem selectDw_ok {b T : Addr} {i a c j : Nat} {s : State} (h : SelCtx b T i a s)
    (hi : i < 27) (hc : c < 3) (hj : j < 4) :
    WP isa (.block (selectDw c j)) s fun t =>
      Rest [.a0, .t1, .t2] s t ∧
      t.mem = s.mem.writeW (b + BitVec.ofNat 64 (64 + 32 * (4 + c) + 8 * j))
        (BitVec.ofNat 64 (selV i a c j)) := by
  unfold selectDw
  rw [WP.block_append_iff, WP.block_append_iff]
  -- The start: the identity's doubleword.
  obtain start : WP isa (.block (if c < 2 ∧ j = 0 then [.load .d .a0 .a3 IDF] else [.li .a0 0])) s fun t =>
      t.gpr .a0 = BitVec.ofNat 64 (if a = 0 then idDw c j else 0) ∧ Rest [.a0, .t1, .t2] s t ∧
        t.mem = s.mem := by
    split
    · rename_i hcj
      refine X448.RISCV64.R64.ld_ok h.ctx.ctx (d := IDF) (by decide) (by decide) fun s₁ u₁ =>
        WP.block_nil ⟨?_, u₁.rest (by decide), u₁.mem⟩
      rw [u₁.gpr, h.idf]
      by_cases a0 : a = 0 <;> simp [a0, hcj, idDw]
    · rename_i hcj
      refine wp_li0 fun s₁ u₁ => WP.block_nil ⟨?_, u₁.rest (by decide), u₁.mem⟩
      rw [u₁.gpr, idDw, ite_eq_right hcj]
      split <;> rfl
  refine WP.mono start fun s₀ ⟨g₀, r₀, m₀⟩ => ?_
  -- The candidates.
  obtain h₀ := h.mono r₀ (by decide) (by rw [m₀]; exact Frame.refl (rs := []) _) (fun _ h => absurd h List.not_mem_nil)
  refine WP.mono (wp_range_flatMap (M := isa)
    (fun n t => SelCtx b T i a t ∧ Rest [.a0, .t1, .t2] s₀ t ∧ t.mem = s₀.mem ∧
      t.gpr .a0 = BitVec.ofNat 64 (if 1 ≤ a ∧ a ≤ n then tblDw i (a - 1) c j else
        if a = 0 then idDw c j else 0))
    (fun n t hn ⟨ht, rt, mt, gt⟩ => ?_) 16 (Nat.le_refl _) s₀
    ⟨h₀, Rest.refl _ _, rfl, by rw [g₀, ite_eq_right (show ¬(1 ≤ a ∧ a ≤ 0) by omega_using [])]⟩) fun s₁ ⟨h₁, r₁, m₁, g₁⟩ => ?_
  · refine WP.mono (selectCand_ok ht hi hc hj hn) fun u ⟨gu, ru, mu⟩ =>
      ⟨ht.mono ru (by decide) (by rw [mu]; exact Frame.refl (rs := []) _) (fun _ h => absurd h List.not_mem_nil),
        rt.trans ru, mu.trans mt, ?_⟩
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
  refine X448.RISCV64.R64.sd_ok h₁.ctx.ctx (d := 64 + 32 * (4 + c) + 8 * j) (by omega_using [hc, hj])
    (by omega_using []) fun t ut => WP.block_nil ⟨r₀.trans (r₁.trans (ut.rest _)), ?_⟩
  obtain sel : (if 1 ≤ a ∧ a ≤ 16 then tblDw i (a - 1) c j else if a = 0 then idDw c j else 0) =
      selV i a c j := by
    unfold selV
    rcases Nat.eq_zero_or_pos a with a0 | apos
    · subst a0
      rw [ite_eq_right (show ¬(1 ≤ 0 ∧ 0 ≤ 16) by omega_using []), ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right (show ¬(a = 0) by omega_using [apos]), ite_eq_right (show ¬(a = 0) by omega_using [apos])]
      by_cases ha : a ≤ 16
      · rw [ite_eq_left ⟨apos, ha⟩, ite_eq_left ha]
      · rw [ite_eq_right (fun h => ha h.2), ite_eq_right ha]
  rw [ut.mem, m₁, m₀, g₁, sel]

/-- The slots 4–6 the selection writes. -/
abbrev selR (b : Addr) : Region := ⟨b + BitVec.ofNat 64 192, 96⟩

theorem selR_ok (b : Addr) : ∀ r ∈ [selR b], (digR b).Disjoint r ∧ Region.Sub r ⟨b, 8192⟩ := by
  intro r hr
  rw [List.mem_singleton.mp hr]
  exact ⟨Offset.disjoint _ (by decide) (by decide) (by decide), Offset.sub_base _ (by decide)⟩

/-- The selection's invariant after `q` doublewords. -/
structure SelInv (b T : Addr) (i a : Nat) (s₀ : State) (q : Nat) (s : State) : Prop where
  sel : SelCtx b T i a s
  rest : Rest [.a0, .t1, .t2] s₀ s
  frame : Frame [selR b] s₀.mem s.mem
  dws : ∀ q' < q, X448.RISCV64.R64.dw s.mem b (192 + 8 * q') = selV i a (q' / 4) (q' % 4)

theorem combSelect_ok {b T : Addr} {i a : Nat} {s : State} (h : SelCtx b T i a s) (hi : i < 27) :
    WP isa (.block combSelect) s fun t =>
      Rest [.a0, .t1, .t2] s t ∧ Frame [selR b] s.mem t.mem ∧
      ∀ q < 12, X448.RISCV64.R64.dw t.mem b (192 + 8 * q) = selV i a (q / 4) (q % 4) := by
  unfold combSelect
  refine WP.mono (wp_range_flatMap (M := isa) (SelInv b T i a s) (fun q t hq h => ?_) 12
    (Nat.le_refl _) s ⟨h, Rest.refl _ _, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    fun t h => ⟨h.rest, h.frame, h.dws⟩
  obtain e : 64 + 32 * (4 + q / 4) + 8 * (q % 4) = 192 + 8 * q := by omega_using []
  refine WP.mono (selectDw_ok h.sel hi (by omega_using [hq]) (Nat.mod_lt _ (by decide))) fun u ⟨ru, mu⟩ => ?_
  rw [e] at mu
  obtain fw : Frame [selR b] t.mem u.mem := by
    rw [mu]
    exact frame_write (Frame.refl _ _) (List.mem_singleton_self _) _
      (Offset.contains b (by omega_using []) (by omega_using [hq]) (by omega_using []))
  refine ⟨h.sel.mono ru (by decide) fw (selR_ok b), h.rest.trans ru, h.frame.trans fw, fun q' hq' => ?_⟩
  rw [mu]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hq' with hq' | rfl
  · rw [X448.RISCV64.R64.dw_write_other _ _ _ (by omega_using [hq']) (by omega_arith) (by omega_using [hq])]
    exact h.dws q' hq'
  · rw [X448.RISCV64.R64.dw_write_self, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (selV_lt i a _ _)]

/-! ## The slots -/

theorem val4_digits (v : Nat) :
    R64.val4 (fun j => v / 2 ^ (64 * j) % 2 ^ 64) = v % 2 ^ 256 := by
  simp only [R64.val4, Nat.mul_zero, Nat.mul_one, show 64 * 2 = 128 from rfl, show 64 * 3 = 192 from rfl,
    Nat.pow_zero, Nat.div_one]
  omega_using []

/-- The selected entry's coordinate `c` in slot `4 + c`. -/
theorem sel_env {m : Mem} {b : Addr} {i a : Nat} (hi : i < 26) (ha : a ≤ 16)
    (h : ∀ q < 12, X448.RISCV64.R64.dw m b (192 + 8 * q) = selV i a (q / 4) (q % 4))
    (sl : Slot) (c : Nat) (hc : c < 3) (hs : sl.val = 4 + c) :
    env m b sl = combCoord (Comb26.combCached i a) c := by
  obtain hv : V m b (offset sl) = (combCoord (Comb26.combCached i a) c).val := by
    rw [R64.V_eq4]
    obtain hl : ∀ j < 4, X448.RISCV64.R64.ew m b (offset sl) j =
        (combCoord (Comb26.combCached i a) c).val / 2 ^ (64 * j) % 2 ^ 64 := fun j hj => by
      obtain e := h (4 * c + j) (by omega_using [hc, hj])
      rw [selV_eq hi ha (by omega_using [hc, hj]) (by omega_using [hj])] at e
      rw [show (4 * c + j) / 4 = c by omega_using [hj], show (4 * c + j) % 4 = j by omega_using [hj],
        show 192 + 8 * (4 * c + j) = offset sl + 8 * j by simp only [offset, hs]; omega_using []] at e
      exact e
    rw [R64.val4_congr hl, val4_digits,
      Nat.mod_eq_of_lt (Nat.lt_trans (combCoord (Comb26.combCached i a) c).isLt (by decide))]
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

/-- A field operation that is not a call. -/
def fieldOpInl : FieldOp → Bool
  | .mulc _ _ _ => false
  | _ => true

theorem fieldOp_code {op : FieldOp} (h : fieldOpInl op = true) : op.code = .block op.instrs := by
  cases op <;> first | rfl | simp [fieldOpInl] at h

/-- Field operations that are not calls run as one block. -/
theorem fieldCode_flat : ∀ (ops : List FieldOp), (∀ op ∈ ops, fieldOpInl op = true) → ∀ {s : State}
    {Q : State → Prop}, WP isa (fieldCode ops) s Q → WP isa (.block (ops.flatMap FieldOp.instrs)) s Q
  | [], _, _, _, h => h
  | op :: ops, hi, s, Q, h => by
    rw [List.flatMap_cons, WP.block_append_iff]
    rw [fieldCode, WP.seq_iff, fieldOp_code (hi op List.mem_cons_self)] at h
    exact WP.mono h fun t ht => fieldCode_flat ops (fun o ho => hi o (List.mem_cons_of_mem _ ho)) ht

theorem addParts : addPart1 ++ addPart2 = addAffineOps := rfl

/-- The table is apart from the working space's first 2048 bytes, as the woven step needs. -/
theorem tabApart_of {s : State} {b T : Addr} {i : Nat} (hi : i < 27) (h3 : s.gpr .a3 = b)
    (h2 : s.gpr .s2 = T + BitVec.ofNat 64 (1536 * i)) (apart : (TBL T).Disjoint ⟨b, 8192⟩) :
    Interleave.TabApart .a3 .s2 2048 1536 s := by
  intro o ho o' ho' e
  rw [h3, h2, BitVec.add_assoc, ← BitVec.ofNat_add] at e
  exact apart _ (Offset.contains_base T (n := 1) (by omega_using [hi, ho']) (by omega_using [hi, ho']))
    (e ▸ Offset.contains_base b (n := 1) (by omega_using [ho]) (by omega_using [ho]))

/-- The second half of the addition and the selection are independent. -/
theorem addSelect_indep : (((Interleave.footprints .a3 .s2 2048 1536).blockFp (addPart2.flatMap FieldOp.instrs)).bind
    fun A => ((Interleave.footprints .a3 .s2 2048 1536).blockFp combSelect).map fun B => Interleave.Fp.indep A B) =
    some true := by
  lit_decide

/-! ## The doublings -/

/-- `n` doublings. -/
def dblN (p : Spec.Ed25519.Point) : Nat → Spec.Ed25519.Point
  | 0 => p
  | n + 1 => dblPoint (dblN p n)

/-- After `dblOpsXYZ`, slots 11 and 14 hold the double's `E` and `H`, whose product is its `T`. -/
theorem dblOpsXYZ_ET (e : Env) :
    evalOps dblOpsXYZ e 11 * evalOps dblOpsXYZ e 14 = (dblPoint (point e 0 1 2 3)).T := rfl

/-- `T = EH`: the point whose `X`, `Y` and `Z` slots 0–2 hold and whose `T` is `EH`. -/
theorem mulT_eval (e : Env) {q : Spec.Ed25519.Point} {t : Spec.X25519.Fe}
    (hq : point e 0 1 2 3 = { q with T := t }) (hT : e 11 * e 14 = q.T) :
    point (evalOps [.mul 3 11 14] e) 0 1 2 3 = q := by
  obtain hx : e 0 = q.X := congrArg Spec.Ed25519.Point.X hq
  obtain hy : e 1 = q.Y := congrArg Spec.Ed25519.Point.Y hq
  obtain hz : e 2 = q.Z := congrArg Spec.Ed25519.Point.Z hq
  show (⟨e 0, e 1, e 2, e 11 * e 14⟩ : Spec.Ed25519.Point) = q
  rw [hx, hy, hz, hT]

/-- `n + 1` doublings: `2 ^ (n + 1)` times the point. -/
theorem dblN_rep {p : Spec.Ed25519.Point} {a : Edwards.EPoint Proof.Ed25519.dZ} (h : RepP p a) :
    ∀ n, Rep (dblN p (n + 1)) ((2 ^ (n + 1) : Nat) • a)
  | 0 => by
    obtain h1 := dblPoint_rep h
    rw [← two_nsmul] at h1
    exact h1
  | n + 1 => by
    obtain h2 := dblPoint_rep (dblN_rep h n).proj
    rw [← two_nsmul, smul_smul] at h2
    rw [pow_succ 2 (n + 1), Nat.mul_comm]
    show Rep (dblPoint (dblN p (n + 1))) _
    exact h2

/-- After `5 - n` of the loop's doublings from `p`, with `n` left (`s6`). -/
structure CDblInv (b : Addr) (s0 : State) (p : Spec.Ed25519.Point) (n : Nat) (t : State) : Prop where
  lo : 1 ≤ n
  hi : n ≤ 5
  ctx : Ctx8 b t
  s6 : t.gpr .s6 = BitVec.ofNat 64 n
  rest : Rest (.s6 :: fclob) s0 t
  frame : Frame [FA b] s0.mem t.mem
  keep : ∀ i : Slot, (4 ≤ i.val ∧ i.val < 8 ∨ 15 ≤ i.val) → env t.mem b i = env s0.mem b i
  pt : ∃ T, point (env t.mem b) 0 1 2 3 = { dblN p (5 - n) with T := T }
  et : n < 5 → env t.mem b 11 * env t.mem b 14 = (dblN p (5 - n)).T

/-- After the loop: five doublings but `T`, and `EH`. -/
structure CDblPost (b : Addr) (s0 : State) (p : Spec.Ed25519.Point) (t : State) : Prop where
  ctx : Ctx8 b t
  rest : Rest (.s6 :: fclob) s0 t
  frame : Frame [FA b] s0.mem t.mem
  keep : ∀ i : Slot, (4 ≤ i.val ∧ i.val < 8 ∨ 15 ≤ i.val) → env t.mem b i = env s0.mem b i
  pt : ∃ T, point (env t.mem b) 0 1 2 3 = { dblN p 5 with T := T }
  et : env t.mem b 11 * env t.mem b 14 = (dblN p 5).T

private theorem sub_one_fact : ∀ n < 6, 1 ≤ n → BitVec.ofNat 64 n - BitVec.ofNat 64 1 = BitVec.ofNat 64 (n - 1) ∧
    (BitVec.ofNat 64 (n - 1) != 0) = decide (n - 1 ≠ 0) := by decide

theorem combDblLoop_ok {b : Addr} {s0 : State} {p : Spec.Ed25519.Point} {n : Nat} {t : State}
    (h : CDblInv b s0 p n t) :
    WP isa (.loop (.seq (.call "vg_ed25519_verify_double_xyz" doubleXYZ) (.block [.addi .s6 .s6 (-1)]))
      (.nonzero .s6)) t (CDblPost b s0 p) := by
  refine WP.loop (M := isa) (CDblInv b s0 p) (fun n t h => ?_) n t h
  refine WP.seq (WP.mono (doubleXYZCall_ok h.ctx.ctx h.ctx.ws) fun v ⟨kv, ev⟩ => ?_)
  refine wp_subi (imm := 1) (by decide) fun u uu => WP.block_nil ?_
  obtain ⟨T, pt⟩ := h.pt
  have hn := h.lo
  have hn5 := h.hi
  obtain sf := sub_one_fact n (by omega_using [hn5]) hn
  obtain hk : 5 - (n - 1) = 5 - n + 1 := by omega_using [hn, hn5]
  obtain pv : point (env u.mem b) 0 1 2 3 = { dblN p (5 - (n - 1)) with T := env t.mem b 3 } := by
    rw [uu.mem, ev, dblOpsXYZ_eval, pt, dblPoint_T, hk]; rfl
  obtain ev' : env u.mem b 11 * env u.mem b 14 = (dblN p (5 - (n - 1))).T := by
    rw [uu.mem, ev, dblOpsXYZ_ET, pt, dblPoint_T, hk]; rfl
  obtain e6 : u.gpr .s6 = BitVec.ofNat 64 (n - 1) := by
    rw [uu.gpr, kv.rest.gpr _ (by decide), h.s6, sf.1]
  obtain ru' : Rest (.s6 :: fclob) t u := (kv.rest.mono (by decide)).trans (uu.rest (by decide))
  obtain hcu : Ctx8 b u := h.ctx.of_rest ru' (by decide)
  obtain fu : Frame [FA b] s0.mem u.mem := by rw [uu.mem]; exact h.frame.trans kv.frame
  obtain ku : ∀ i : Slot, (4 ≤ i.val ∧ i.val < 8 ∨ 15 ≤ i.val) → env u.mem b i = env s0.mem b i := fun i hi => by
    rw [uu.mem, ev, dblOpsXYZ_keep _ i hi, h.keep i hi]
  rw [eval_nonzero, e6, sf.2]
  by_cases h1 : n = 1
  · subst h1
    exact .inl ⟨by simp, hcu, h.rest.trans ru', fu, ku, ⟨_, pv⟩, ev'⟩
  · exact .inr ⟨by rw [decide_eq_true (by omega_using [hn, h1] : n - 1 ≠ 0)], n - 1, by omega_using [hn],
      by omega_using [hn, h1], by omega_using [hn5], hcu, e6, h.rest.trans ru', fu, ku, ⟨_, pv⟩, fun _ => ev'⟩

/-- **Five doublings**, by the loop of calls and `T = EH`. -/
theorem combDbls_ok {b : Addr} {s : State} (hc : Ctx8 b s) :
    WP isa (combDbls 5) s fun t => Rest (.s6 :: fclob) s t ∧ Frame [FA b] s.mem t.mem ∧
      point (env t.mem b) 0 1 2 3 = dblN (point (env s.mem b) 0 1 2 3) 5 ∧
      ∀ i : Slot, (4 ≤ i.val ∧ i.val < 8 ∨ 15 ≤ i.val) → env t.mem b i = env s.mem b i := by
  unfold combDbls
  refine WP.seq (wp_li (imm := 5) (by decide) fun s1 u1 => WP.block_nil ?_)
  obtain hc1 : Ctx8 b s1 := hc.of_rest (u1.rest (ws := [.s6]) (by decide)) (by decide)
  refine WP.seq (WP.mono (combDblLoop_ok (s0 := s) (p := point (env s.mem b) 0 1 2 3) (n := 5)
    ⟨by decide, le_rfl, hc1, u1.gpr, u1.rest (by decide), by rw [u1.mem]; exact Frame.refl _ _,
      fun i _ => by rw [u1.mem],
      ⟨(point (env s.mem b) 0 1 2 3).T, by rw [u1.mem]; rfl⟩, fun h => absurd h (by decide)⟩) fun v hv => ?_)
  obtain ⟨T, pt⟩ := hv.pt
  refine WP.mono (fieldCode_ok _ hv.ctx.ctx hv.ctx.ws) fun t ⟨kt, et⟩ =>
    ⟨hv.rest.trans (kt.rest.mono (by decide)), hv.frame.trans kt.frame, ?_, fun i hi => ?_⟩
  · rw [et, mulT_eval _ pt hv.et]
  · rw [et, ← hv.keep i hi]
    exact Fun.update_of_ne (fun e => by subst e; revert hi; decide) _ _

/-! ## The accumulator -/

/-- Step `n`'s table: `n - 25 ⌊(n + 7) / 32⌋`, `n` for `n < 25`, `n - 25` up to step 50, and
the table of zeros, 26, for step 51, whose entry no step adds. -/
def tIdx (n : Nat) : Nat := n - 25 * ((n + 7) / 32)

theorem tIdx_fact : ∀ n ≤ 52, (n ≤ 51 → tIdx n < 27) ∧
    (n ≤ 50 → tIdx n < 26 ∧ tIdx n = if n < 25 then n else n - 25) := by decide

/-- The accumulator's multiple of `B` after `n` steps (and the doublings after step 24). -/
def accV (S n : Nat) : ℤ :=
  if n < 25 then (Comb26.combStartVal (Comb26.topBit S) : ℤ) + Comb26.oddSumZ S n
  else 32 * ((Comb26.combStartVal (Comb26.topBit S) : ℤ) + Comb26.oddSumZ S 25) + Comb26.evenSumZ S (n - 25)

theorem accV_step {S j : Nat} (h1 : 1 ≤ j) (h51 : j ≤ 51) (h25 : j ≠ 25) :
    accV S j = accV S (j - 1) + Comb26.sdig S (chunk (j - 1)) * 1024 ^ tIdx (j - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega_using [h1]⟩
  rw [Nat.add_sub_cancel]
  obtain ht := ((tIdx_fact k (by omega_using [h51])).2 (by omega_using [h51])).2
  by_cases hk : k < 24
  · rw [accV, ite_eq_left (by omega_using [hk]), accV, ite_eq_left (by omega_using [hk]), chunk,
      ite_eq_left (by omega_using [hk]), ht, ite_eq_left (by omega_using [hk])]
    simp only [Comb26.oddSumZ]
    grind
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 25 := ⟨k - 25, by omega_using [hk, h25]⟩
    rw [accV, ite_eq_right (by omega_using []), accV, ite_eq_right (by omega_using []),
      show m + 25 + 1 - 25 = m + 1 by omega_using [], show m + 25 - 25 = m by omega_using [], chunk,
      ite_eq_right (by omega_using []), ht, ite_eq_right (by omega_using []), Nat.add_sub_cancel]
    simp only [Comb26.evenSumZ]
    grind

theorem accV_25 (S : Nat) : accV S 25 = 32 * (accV S 24 + Comb26.sdig S (chunk 24) * 1024 ^ tIdx 24) := by
  simp only [accV, show ¬(25 < 25) by decide, show 24 < 25 by decide, ↓reduceIte, Nat.sub_self,
    Comb26.evenSumZ, show chunk 24 = 2 * 24 + 1 by decide, show tIdx 24 = 24 by decide]
  rw [show (25 : Nat) = 24 + 1 from rfl, Comb26.oddSumZ]
  grind

/-- The accumulator after the last step is `[S]B`. -/
theorem accV_51 {S : Nat} (hS : S < 2 ^ 256) : accV S 51 • baseAff = (S : ℤ) • baseAff := by
  obtain e : accV S 51 = Comb26.combValS S 52 := by
    simp only [accV, Comb26.combValS, show ¬(51 < 25) by decide, show ¬(52 ≤ 26) by decide, ↓reduceIte]
  rw [e]
  exact Comb26.combValS_sum hS

/-- The entry of step `n ≤ 50`, negated for a negative digit, represents its digit's multiple. -/
theorem stepEntry_ok (S n : Nat) (hn : n ≤ 50) :
    ∃ q, (if Comb26.nib S (chunk n) < 16 then Proof.Ed25519.negCached (Comb26.combCached (tIdx n)
        (Comb26.mag (Comb26.nib S (chunk n))))
      else Comb26.combCached (tIdx n) (Comb26.mag (Comb26.nib S (chunk n)))) = Proof.Ed25519.cache q ∧
      q.Z = 1 ∧ Rep q ((Comb26.sdig S (chunk n) * 1024 ^ tIdx n) • baseAff) := by
  obtain ⟨q, h1, h2, h3⟩ := Comb26.combEntry_ok (tIdx n) (Comb26.nib S (chunk n)) ((tIdx_fact n (by omega_using [hn])).2 hn).1
    (Nat.mod_lt _ (by decide))
  exact ⟨q, h1, h2, by simpa only [Comb26.sdig] using h3⟩

/-! ## The negation -/

theorem combNeg_ok {b : Addr} {s : State} (hc : Ctx8 b s) {i n : Nat}
    (sgn : s.mem.readW (b + BitVec.ofNat 64 SGN) 64 = maskB (decide (n < 16)))
    (ent : ∀ c < 3, ∀ sl : Slot, sl.val = 4 + c →
      env s.mem b sl = combCoord (Comb26.combCached i (Comb26.mag n)) c)
    (e21 : env s.mem b 21 = 0) {q : Spec.Ed25519.Point}
    (hq : (if n < 16 then Proof.Ed25519.negCached (Comb26.combCached i (Comb26.mag n))
      else Comb26.combCached i (Comb26.mag n)) = Proof.Ed25519.cache q) :
    WP isa combNeg s fun t => Rest fclob s t ∧ Frame [FA b] s.mem t.mem ∧
      env t.mem b 4 = q.Y - q.X ∧ env t.mem b 5 = q.Y + q.X ∧ env t.mem b 6 = q.T * 2 * Spec.Ed25519.d ∧
      ∀ i : Slot, (i.val < 4 ∨ 8 ≤ i.val) → env t.mem b i = env s.mem b i := by
  rw [combNeg, WP.seq_iff]
  refine WP.mono (fieldCode_ok [.sub 7 21 6] hc.ctx hc.ws) fun w ⟨kw, ew⟩ => ?_
  obtain cw := hc.of_keep kw
  rw [List.singleton_append]
  obtain sgnw : w.mem.readW (b + BitVec.ofNat 64 SGN) 64 = maskB (decide (n < 16)) := by
    rw [rdw_keep kw.frame (by
      simp only [List.mem_singleton, forall_eq]; exact Offset.disjoint _ (by decide) (by decide) (by decide)), sgn]
  refine X448.RISCV64.R64.ld_ok cw.ctx (d := SGN) (by decide) (by decide) fun x₀ ux => ?_
  let sw := (decide (n < 16)).toNat
  obtain hsw : sw ≤ 1 := Bool.toNat_le _
  obtain cx₀ := cw.of_rest (ux.rest (ws := [.t0]) (by decide)) (by decide)
  obtain t0x : x₀.gpr .t0 = 0 - BitVec.ofNat 64 sw := by rw [ux.gpr, sgnw, maskB_eq]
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
    rw [c0] at e4
    rw [c1] at e5
    rw [c2] at e6
    rw [x4, x5, x6, w4, w5, w6, w7, e4, e5, e6, e21]
    obtain hc := congrArg (fun p => (p.X, p.Y, p.Z)) hq
    simp only [Proof.Ed25519.cache, Prod.mk.injEq] at hc
    by_cases hlt : n < 16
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
  rcases hr with rfl | rfl | rfl <;> exact apart.sub_right (Offset.sub_base _ (by decide))

/-- The scalar's copy and the zero after it are apart from what a step writes. -/
theorem scal_stepW (b : Addr) : ∀ r ∈ stepW b, (⟨b + BitVec.ofNat 64 SCAL, 40⟩ : Region).Disjoint r :=
  stepW_apart b (by decide) (by decide) (by decide)

theorem FA_sel (b : Addr) : ∀ r ∈ [FA b], (digR b).Disjoint r ∧ Region.Sub r ⟨b, 8192⟩ := by
  intro r hr
  rw [List.mem_singleton.mp hr]
  exact ⟨Offset.disjoint _ (by decide) (by decide) (by decide), Offset.sub_base _ (by decide)⟩

private theorem maskReg_fclob : ∀ k < 3, maskReg (k + 1) ∉ fclob := by decide

/-- The registers the comb writes. -/
abbrev combR : List Reg := .s0 :: .s1 :: .s2 :: .s5 :: .s6 :: fclob

/-- The region `[d, d + n)` of the working space is apart from slot `sl` unless they meet. -/
theorem slot_apart {b : Addr} (sl : Slot) {d n : Nat} (h : d + n ≤ offset sl ∨ offset sl + 32 ≤ d)
    (hn : d + n ≤ 8192) :
    (⟨b + BitVec.ofNat 64 (offset sl), 32⟩ : Region).Disjoint ⟨b + BitVec.ofNat 64 d, n⟩ :=
  Offset.disjoint _ (by omega_using [h]) (by simp only [offset]; have := sl.isLt; omega_using []) (by omega_using [hn])

/-- The selected entry's slots, and the others, after the selection. -/
theorem sel_slots {b : Addr} {z y : State} (fy : Frame [selR b] z.mem y.mem) :
    ∀ sl : Slot, (sl.val < 4 ∨ 7 ≤ sl.val) → env y.mem b sl = env z.mem b sl := fun sl hs =>
  env_keep fy sl fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact slot_apart sl (by simp only [offset]; have := sl.isLt; omega_using [hs]) (by decide)

/-- The slots, apart from the sign's mask, the flag and the masks. -/
theorem env_digit {b : Addr} {m m' : Mem} (hf : Frame [SGNR b, digR b] m m') : env m' b = env m b :=
  funext fun sl => env_keep hf sl fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact slot_apart sl (by simp only [offset, SGN]; omega_using []) (by decide)
    · exact slot_apart sl (by simp only [offset, IDF]; have := sl.isLt; omega_using []) (by decide)

/-- The digit of step `n ≤ 51`, apart from a frame's regions. -/
theorem digAt_keep {rs : List Region} {m m' : Mem} {b : Addr} (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, (⟨b + BitVec.ofNat 64 SCAL, 40⟩ : Region).Disjoint r) {n : Nat} (hn : n ≤ 51) :
    digAt m' b n = digAt m b n := by
  obtain h4 := (pos_fact n hn).2.2.2
  obtain e : ∀ i ≤ 33, byteAt m' b (SCAL + i) = byteAt m b (SCAL + i) := fun i hi => by
    unfold byteAt
    obtain e := hf.bytes hd (by show (40 : Nat) ≤ 2 ^ 64; decide) (i := i) (show i < 40 by omega_using [hi])
    rw [Offset.add_add] at e
    rw [e]
  unfold digAt
  rw [e _ (by omega_using [h4]), Nat.add_assoc, e _ (by omega_using [h4])]

/-- The loop's invariant, before step `j` (which adds the entry of step `j - 1`). -/
structure CombInv (s₀ : State) (b T : Addr) (S : Nat) (j : Nat) (s : State) : Prop where
  lo : 1 ≤ j
  hi : j ≤ 52
  ctx : Ctx8 b s
  s1 : s.gpr .s1 = BitVec.ofNat 64 j
  s2 : s.gpr .s2 = T + BitVec.ofNat 64 (1536 * tIdx j)
  sym : s.syms combSym = T
  zero : env s.mem b 21 = 0
  acc : Rep (point (env s.mem b) 0 1 2 3) (accV S (j - 1) • baseAff)
  ent : j ≤ 51 → ∀ c < 3, ∀ sl : Slot, sl.val = 4 + c →
    env s.mem b sl = combCoord (Comb26.combCached (tIdx (j - 1)) (Comb26.mag (Comb26.nib S (chunk (j - 1))))) c
  sgn : j ≤ 51 →
    s.mem.readW (b + BitVec.ofNat 64 SGN) 64 = maskB (decide (Comb26.nib S (chunk (j - 1)) < 16))
  rest : Rest combR s₀ s
  frame : Frame (stepW b) s₀.mem s.mem
  scalar : ScalOk s.mem b S

private theorem counter_fact : ∀ j ≤ 51,
    BitVec.ofNat 64 j + BitVec.ofNat 64 1 = BitVec.ofNat 64 (j + 1) ∧
    ((BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 26) == 0) = decide (j = 25) ∧
    ((BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 52) != 0) = decide (j + 1 ≠ 52) := by decide

private theorem tbl_fact : ∀ k ≤ 52,
    (BitVec.ofNat 64 k - ((BitVec.ofNat 64 k + BitVec.ofNat 64 7) >>> 5) * BitVec.ofNat 64 25) *
      BitVec.ofNat 64 1536 = BitVec.ofNat 64 (1536 * tIdx k) := by decide

/-- The address of the table of step `k ≤ 52` into `s2`. -/
theorem combTableAddr_ok {s : State} {T : Addr} {k : Nat} (hk : k ≤ 52) (h1 : s.gpr .s1 = BitVec.ofNat 64 k)
    (hsy : s.syms combSym = T) :
    WP isa (.block combTableAddr) s fun t => t.gpr .s2 = T + BitVec.ofNat 64 (1536 * tIdx k) ∧
      Rest [.a1, .a2, .a5, .s2] s t ∧ t.mem = s.mem ∧ t.syms = s.syms := by
  rw [show combTableAddr = [.addi .a2 .s1 7, .shift .srl .d .a2 .a2 5, .li .a5 25, .mul .a2 .a2 .a5,
      .sub .a1 .s1 .a2, .li .a2 1536, .mul .a1 .a1 .a2] ++
      ([.lla .s2 combSym, .add .s2 .s2 .a1] : List Instr) from rfl]
  refine WP.append (P := fun z => z.gpr .a1 = BitVec.ofNat 64 (1536 * tIdx k) ∧ Rest [.a1, .a2, .a5] s z ∧
      z.mem = s.mem ∧ z.syms = s.syms)
    (WP.of_syms (wp_addi (imm := 7) (by decide) fun z₁ v₁ => wp_srl (by decide) fun z₂ v₂ =>
      wp_li (imm := 25) (by decide) fun z₃ v₃ => wp_mul fun z₄ v₄ =>
      wp_sub fun z₅ v₅ => wp_li (imm := 1536) (by decide) fun z₆ v₆ => wp_mul fun z₇ v₇ =>
      WP.block_nil fun sy => ⟨?_, ?_, ?_, sy⟩))
    fun z ⟨z1, zr, zm, zsy⟩ => WP.of_syms (wp_lla fun z₁₀ v₁₀ sy₁₀ => wp_add fun z₁₁ v₁₁ =>
      WP.block_nil fun sy => ⟨?_, (zr.mono (by decide)).trans ((v₁₀.rest (by decide)).trans (v₁₁.rest (by decide))),
        by rw [v₁₁.mem, v₁₀.mem, zm], sy.trans zsy⟩)
  · obtain e1 : z₄.gpr .s1 = BitVec.ofNat 64 k := by
      rw [v₄.other _ (by decide), v₃.other _ (by decide), v₂.other _ (by decide), v₁.other _ (by decide), h1]
    obtain e4 : z₄.gpr .a2 = ((BitVec.ofNat 64 k + BitVec.ofNat 64 7) >>> 5) * BitVec.ofNat 64 25 := by
      rw [v₄.gpr, v₃.gpr, v₃.other .a2 (by decide), v₂.gpr, v₁.gpr, h1]
    rw [v₇.gpr, v₆.gpr, v₆.other .a1 (by decide), v₅.gpr, e1, e4]
    exact tbl_fact k hk
  · exact (v₁.rest (by decide)).trans ((v₂.rest (by decide)).trans ((v₃.rest (by decide)).trans
      ((v₄.rest (by decide)).trans ((v₅.rest (by decide)).trans ((v₆.rest (by decide)).trans
      (v₇.rest (by decide)))))))
  · rw [v₇.mem, v₆.mem, v₅.mem, v₄.mem, v₃.mem, v₂.mem, v₁.mem]
  · rw [v₁₁.gpr, v₁₀.gpr, v₁₀.other .a1 (by decide), z1, zsy, hsy]

theorem combStep_ok {s₀ s : State} {b T : Addr} {S j : Nat} (E : CombEnv s₀ b T)
    (h : CombInv s₀ b T S j s) (hj : j ≤ 51) :
    WP isa combStep s fun t => isa.eval (.nonzero .a4) t = some (decide (j + 1 ≠ 52)) ∧
      CombInv s₀ b T S (j + 1) t := by
  obtain h1 := h.lo
  obtain cf := counter_fact j hj
  obtain hrr : s.rd ++ s.wr = s₀.rd ++ s₀.wr := by rw [h.rest.rd, h.rest.wr]
  obtain hT : TblAt s T := E.tbl.of_frame hrr h.frame (tbl_stepW E.apart)
  obtain ⟨q, hq, hqz, hrq⟩ := stepEntry_ok S (j - 1) (by omega_using [h1, hj])
  obtain hti := tIdx_fact j (by omega_using [hj])
  rw [combStep]
  -- The negation of the entry of step `j - 1`.
  refine WP.seq (WP.mono_syms (combNeg_ok h.ctx (h.sgn hj) (h.ent hj) h.zero hq)
    fun w ⟨rw', fw, w4, w5, w6, wk⟩ syw => ?_)
  obtain cw : Ctx8 b w := h.ctx.of_rest rw' (by decide)
  -- The digit of step `j`.
  refine WP.seq (WP.mono_syms (combDigit_ok cw hj (by rw [rw'.gpr _ (by decide), h.s1]))
    fun u ⟨ru, fu, usgn, uidf, ureg, umsk⟩ syu => ?_)
  obtain xw : digAt w.mem b j = digAt s.mem b j :=
    digAt_keep fw (fun r hr => scal_stepW b r (by simp only [List.mem_singleton] at hr; simp [hr])) hj
  rw [xw] at usgn uidf ureg umsk
  obtain cu := cw.of_rest ru (by decide)
  -- The first half of the addition.
  refine WP.seq (WP.mono_syms (fieldCode_ok addPart1 cu.ctx cu.ws) fun v ⟨kv, ev⟩ syv => ?_)
  obtain cv := cu.of_keep kv
  obtain fv : Frame (stepW b) s.mem v.mem :=
    (fw.mono (by simp)).trans ((fu.mono (by simp)).trans (kv.frame.mono (by simp)))
  obtain hTv : TblAt v T := hT.of_frame (by rw [kv.rest.rd, kv.rest.wr, ru.rd, ru.wr, rw'.rd, rw'.wr]) fv
    (tbl_stepW E.apart)
  obtain hsel : SelCtx b T (tIdx j) (Comb26.mag (digAt s.mem b j)) v :=
    ⟨cv, by rw [kv.rest.gpr _ (by decide), ru.gpr _ (by decide), rw'.gpr _ (by decide), h.s2],
      fun k hk => by rw [kv.rest.gpr _ (maskReg_fclob k hk)]; exact ureg k hk,
      fun k h3 hk => by
        rw [rdw_keep kv.frame fun r hr => (FA_sel b r hr).1.sub_left
          (Offset.sub b (by simp only [IDF, MSK]; omega_using []) (by simp only [IDF, MSK]; omega_using [hk]))]
        exact umsk k h3 hk,
      by rw [rdw_keep kv.frame fun r hr => (FA_sel b r hr).1.sub_left (Offset.sub b (by decide) (by decide))]; exact uidf,
      hTv, E.apart⟩
  -- The second half of the addition, woven with the selection of the entry of step `j`.
  obtain woven : WP isa (.block addSelect) v fun y =>
      ∃ z, Keep b v z ∧ env z.mem b = evalOps addPart2 (env v.mem b) ∧ Rest [.a0, .t1, .t2] z y ∧
        Frame [selR b] z.mem y.mem ∧
        ∀ q < 12, X448.RISCV64.R64.dw y.mem b (192 + 8 * q) =
          selV (tIdx j) (Comb26.mag (digAt s.mem b j)) (q / 4) (q % 4) := by
    unfold addSelect
    refine Interleave.weave_tab addSelect_indep (tabApart_of (hti.1 hj) cv.a3 hsel.s2 E.apart) ?_
    refine fieldCode_flat addPart2 (by decide) (WP.mono (fieldCode_ok addPart2 cv.ctx cv.ws) fun z ⟨kz, ez⟩ => ?_)
    exact WP.mono (combSelect_ok (hsel.mono kz.rest (by decide) kz.frame (FA_sel b)) (hti.1 hj)) fun y ⟨ry, fy, ly⟩ =>
      ⟨z, kz, ez, ry, fy, ly⟩
  refine WP.seq (WP.mono_syms woven fun y ⟨z, kz, ez, ry, fy, ly⟩ syy => ?_)
  obtain cz : Ctx8 b z := cv.of_keep kz
  obtain cy : Ctx8 b y := cz.of_rest ry (by decide)
  obtain fsel : Frame [FA b] z.mem y.mem :=
    fy.sub fun r hr => ⟨FA b, List.mem_singleton_self _, by
      rw [List.mem_singleton.mp hr]; exact Offset.sub _ (by decide) (by decide)⟩
  obtain fy' : Frame (stepW b) s.mem y.mem := fv.trans ((kz.frame.mono (by simp)).trans (fsel.mono (by simp)))
  obtain eu : env u.mem b = env w.mem b := env_digit fu
  obtain ey : ∀ sl : Slot, (sl.val < 4 ∨ 7 ≤ sl.val) →
      env y.mem b sl = evalOps addAffineOps (env w.mem b) sl := fun sl hs => by
    rw [sel_slots fy sl hs, ez, ev, eu, ← addParts]
    simp only [evalOps, List.foldl_append]
  -- The accumulator after the addition.
  obtain acc' : Rep (point (env y.mem b) 0 1 2 3)
      ((accV S (j - 1) + Comb26.sdig S (chunk (j - 1)) * 1024 ^ tIdx (j - 1)) • baseAff) := by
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
  obtain yent : j + 1 ≤ 51 → ∀ c < 3, ∀ sl : Slot, sl.val = 4 + c →
      env y.mem b sl = combCoord (Comb26.combCached (tIdx j) (Comb26.mag (Comb26.nib S (chunk j)))) c := by
    intro hj1 c hc sl hs
    obtain hn : digAt s.mem b j = Comb26.nib S (chunk j) := digAt_eq h.scalar (by omega_using [hj1])
    obtain nl : Comb26.nib S (chunk j) < 32 := Nat.mod_lt _ (by decide)
    rw [hn] at ly
    exact sel_env ((hti.2 (by omega_using [hj1])).1) (mag_le nl) ly sl c hc hs
  obtain ysgn : y.mem.readW (b + BitVec.ofNat 64 SGN) 64 = maskB (decide (digAt s.mem b j < 16)) := by
    rw [rdw_keep (kv.frame.trans (kz.frame.trans fsel)) (by
      simp only [List.mem_singleton, forall_eq]; exact Offset.disjoint _ (by decide) (by decide) (by decide)), usgn]
  obtain yr : Rest combR s y :=
    (rw'.mono (by decide)).trans ((ru.mono (by decide)).trans ((kv.rest.mono (by decide)).trans
      ((kz.rest.mono (by decide)).trans (ry.mono (by decide)))))
  obtain y1 : y.gpr .s1 = BitVec.ofNat 64 j := by
    rw [ry.gpr _ (by decide), kz.rest.gpr _ (by decide), kv.rest.gpr _ (by decide), ru.gpr _ (by decide),
      rw'.gpr _ (by decide), h.s1]
  obtain ysy : y.syms combSym = T := by rw [syy, syv, syu, syw, h.sym]
  -- The end of the step: `a4` nonzero while another step follows.
  obtain fin : ∀ t : State, Ctx8 b t → t.gpr .s1 = BitVec.ofNat 64 (j + 1) →
      t.gpr .s2 = T + BitVec.ofNat 64 (1536 * tIdx (j + 1)) → t.syms combSym = T → env t.mem b 21 = 0 →
      Rep (point (env t.mem b) 0 1 2 3) (accV S j • baseAff) →
      (j + 1 ≤ 51 → ∀ c < 3, ∀ sl : Slot, sl.val = 4 + c →
        env t.mem b sl = combCoord (Comb26.combCached (tIdx j) (Comb26.mag (Comb26.nib S (chunk j)))) c) →
      (j + 1 ≤ 51 → t.mem.readW (b + BitVec.ofNat 64 SGN) 64 = maskB (decide (Comb26.nib S (chunk j) < 16))) →
      Rest combR s t → Frame (stepW b) s.mem t.mem →
      WP isa (.block [.addi .a4 .s1 (-52)]) t fun t' => isa.eval (.nonzero .a4) t' = some (decide (j + 1 ≠ 52)) ∧
        CombInv s₀ b T S (j + 1) t' := by
    intro t ct t1 t2 tsy t21 tacc tent tsgn tr tf
    refine WP.of_syms (wp_subi (imm := 52) (by decide) fun t' ut => WP.block_nil fun syt => ⟨?_, ?_⟩)
    · rw [eval_nonzero, ut.gpr, t1, cf.2.2]
    · obtain tr' : Rest combR s t' := tr.trans (ut.rest (by decide))
      refine ⟨by omega_using [], by omega_using [hj], ct.of_rest (ut.rest (ws := [.a4]) (by decide)) (by decide),
        by rw [ut.other _ (by decide), t1], by rw [ut.other _ (by decide), t2], by rw [syt, tsy],
        by rw [ut.mem]; exact t21, by rw [ut.mem, Nat.add_sub_cancel]; exact tacc, fun hj1 => ?_, fun hj1 => ?_,
        h.rest.trans tr', h.frame.trans (by rw [ut.mem]; exact tf), ?_⟩
      · rw [ut.mem, Nat.add_sub_cancel]; exact tent hj1
      · rw [ut.mem, Nat.add_sub_cancel]; exact tsgn hj1
      · rw [ut.mem]; exact h.scalar.of_frame tf (scal_stepW b)
  -- The counter and the next step's table.
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.of_syms (wp_addi (imm := 1) (by decide) fun z₁ v₁ => WP.block_nil fun sy₁ => ?_)
  refine WP.mono_syms (combTableAddr_ok (T := T) (k := j + 1) (by omega_using [hj]) (by rw [v₁.gpr, y1, cf.1])
    (by rw [sy₁, ysy])) fun z₂ ⟨g₂, r₂, m₂, _⟩ sy₂ => ?_
  refine WP.of_syms (wp_subi (imm := 26) (by decide) fun z₃ v₃ => WP.block_nil fun sy₃ => ?_)
  obtain z3r : Rest combR y z₃ :=
    (v₁.rest (by decide)).trans ((r₂.mono (by decide)).trans (v₃.rest (by decide)))
  obtain z3m : z₃.mem = y.mem := by rw [v₃.mem, m₂, v₁.mem]
  obtain z3sy : z₃.syms combSym = T := by
    rw [sy₃, sy₂, sy₁, ysy]
  obtain cz3 : Ctx8 b z₃ := cy.of_rest z3r (by decide)
  obtain z31 : z₃.gpr .s1 = BitVec.ofNat 64 (j + 1) := by
    rw [v₃.other _ (by decide), r₂.gpr _ (by decide), v₁.gpr, y1, cf.1]
  obtain z32 : z₃.gpr .s2 = T + BitVec.ofNat 64 (1536 * tIdx (j + 1)) := by
    rw [v₃.other _ (by decide), g₂]
  obtain z3a : z₃.gpr .a1 = BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 26 := by
    rw [v₃.gpr, r₂.gpr _ (by decide), v₁.gpr, y1, cf.1]
  obtain z3f : Frame (stepW b) s.mem z₃.mem := by rw [z3m]; exact fy'
  obtain zsgn : j + 1 ≤ 51 →
      z₃.mem.readW (b + BitVec.ofNat 64 SGN) 64 = maskB (decide (Comb26.nib S (chunk j) < 16)) := fun hj1 => by
    rw [z3m, ysgn, digAt_eq h.scalar (by omega_using [hj1])]
  -- The doublings after step 24.
  refine WP.seq (WP.ite (decide (j = 25)) (by rw [eval_zero, z3a, cf.2.1]) (fun hb => ?_) (fun hb => ?_))
  · obtain hj25 : j = 25 := of_decide_eq_true hb
    refine WP.mono_syms (combDbls_ok cz3) fun t ⟨rt, ft, pt, kt⟩ syt => fin t (cz3.of_rest rt (by decide))
      (by rw [rt.gpr _ (by decide), z31]) (by rw [rt.gpr _ (by decide), z32]) (by rw [syt, z3sy])
      (by rw [kt 21 (.inr (by decide)), z3m, y21]) ?_ (fun hj1 c hc sl hs => by
        rw [kt sl (.inl ⟨by omega_using [hs], by omega_using [hs, hc]⟩), z3m]; exact yent hj1 c hc sl hs)
      (fun hj1 => by
        rw [rdw_keep ft (by
          simp only [List.mem_singleton, forall_eq]; exact Offset.disjoint _ (by decide) (by decide) (by decide))]
        exact zsgn hj1)
      ((yr.trans z3r).trans (rt.mono (by decide))) (z3f.trans (ft.mono (by simp)))
    subst hj25
    rw [pt, z3m, accV_25]
    obtain a := dblN_rep (Rep.proj acc') 4
    rw [show ((2 ^ (4 + 1) : Nat) • ((accV S (25 - 1) + Comb26.sdig S (chunk (25 - 1)) * 1024 ^ tIdx (25 - 1)) •
        baseAff) : Edwards.EPoint Proof.Ed25519.dZ) =
        (32 * (accV S 24 + Comb26.sdig S (chunk 24) * 1024 ^ tIdx 24)) • baseAff by
      rw [← natCast_zsmul, smul_smul]; rfl] at a
    exact a
  · obtain hj25 : j ≠ 25 := of_decide_eq_false hb
    refine WP.block_nil (fin z₃ cz3 z31 z32 z3sy (by rw [z3m, y21]) ?_ (fun hj1 c hc sl hs => by
      rw [z3m]; exact yent hj1 c hc sl hs) zsgn (yr.trans z3r) z3f)
    rw [z3m, accV_step h1 hj hj25]
    exact acc'

/-! ## The loop -/

/-- The loop, from step `j₀` to the end. -/
theorem combSteps_ok {s₀ s : State} {b T : Addr} {S j₀ : Nat} (E : CombEnv s₀ b T)
    (h : CombInv s₀ b T S j₀ s) (hj₀ : j₀ ≤ 51) :
    WP isa (.loop combStep (.nonzero .a4)) s fun t => CombInv s₀ b T S 52 t := by
  apply WP.loop (fun n t => CombInv s₀ b T S (52 - n) t ∧ 0 < n ∧ n ≤ 51) (n := 52 - j₀)
  · intro n t ⟨ht, hn0, hn⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega_using [hn0]⟩
    refine WP.mono (combStep_ok E ht (by omega_using [])) fun u ⟨ue, hu⟩ => ?_
    by_cases hk : k = 0
    · subst hk
      exact Or.inl ⟨by rw [ue]; rfl, hu⟩
    · refine Or.inr ⟨by rw [ue]; simp only [show 52 - (k + 1) + 1 ≠ 52 by omega_using [hk], ne_eq,
        not_false_eq_true, decide_true], k, by omega_using [], ?_, by omega_using [hk], by omega_using [hn]⟩
      rw [show 52 - k = 52 - (k + 1) + 1 by omega_using [hn]]; exact hu
  · exact ⟨by rw [show 52 - (52 - j₀) = j₀ by omega_using [hj₀]]; exact h, by omega_using [hj₀, h.lo],
      by omega_using [h.lo]⟩

/-! ## The scalar's copy -/

private theorem byte_rt (x : BitVec 8) : (x.setWidth 64).setWidth 8 = x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [BitVec.toNat_setWidth]
  omega_using []

theorem combCopy_ok {s : State} {b P : Addr} (hc : Ctx8 b s) (hp : s.gpr .s0 = P)
    (hr : ∀ k < 32, InRegions (s.rd ++ s.wr) (P + BitVec.ofNat 64 k) 1)
    (hsep : (⟨P, 32⟩ : Region).Disjoint (scalR b)) :
    WP isa (.block combCopy) s fun t => Rest [.a4] s t ∧ Frame [scalR b] s.mem t.mem ∧
      ∀ k < 32, t.mem (b + BitVec.ofNat 64 (SCAL + k)) = s.mem (P + BitVec.ofNat 64 k) := by
  obtain src : ∀ k < 32, ∀ m : Mem, Frame [scalR b] s.mem m →
      m (P + BitVec.ofNat 64 k) = s.mem (P + BitVec.ofNat 64 k) := fun k hk m hf =>
    hf _ fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact fun hc' => hsep _ (Offset.contains_base P (by omega_using [hk]) (by omega_using [hk])) hc'
  refine wp_range_flatMap (M := isa) (fun (k : Nat) (t : State) => Rest [.a4] s t ∧ Frame [scalR b] s.mem t.mem ∧
      ∀ i < k, t.mem (b + BitVec.ofNat 64 (SCAL + i)) = s.mem (P + BitVec.ofNat 64 i))
    (fun (k : Nat) (t : State) hk ⟨rt, ft, ct⟩ => ?_) 32 le_rfl s
    ⟨Rest.refl _ _, Frame.refl _ _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  refine wp_lbu (a := P + BitVec.ofNat 64 k) (by omega_using [hk])
    (by rw [rt.gpr _ (by decide), hp])
    (by rw [rt.rd, rt.wr]; exact hr k hk) fun t₁ u₁ => ?_
  refine wp_sb (a := b + BitVec.ofNat 64 (SCAL + k)) (by simp only [SCAL]; omega_using [hk])
    (by rw [u₁.other _ (by decide), rt.gpr _ (by decide), hc.a3])
    (by rw [u₁.wr, rt.wr]; exact hc.inW (by simp only [SCAL]; omega_using [hk]))
    fun t₂ u₂ => WP.block_nil ?_
  obtain m2 : t₂.mem = t.mem.writeW (b + BitVec.ofNat 64 (SCAL + k)) (t.mem (P + BitVec.ofNat 64 k)) := by
    rw [u₂.mem, u₁.gpr, u₁.mem, byte_rt]
  refine ⟨rt.trans ((u₁.rest (by decide)).trans (u₂.rest _)), ?_, fun i hi => ?_⟩
  · rw [m2]
    exact ft.writeW (List.mem_singleton_self _) _
      (Offset.contains b (d := SCAL + k) (n := 1) (e := SCAL) (k := 32) (by omega_using []) (by omega_using [hk])
        (by simp only [SCAL]; omega_using []))
  · rw [m2, VG.WriteBytes.writeW8_apply]
    by_cases hik : i = k
    · subst hik
      rw [ite_eq_left rfl]
      exact src i hk _ ft
    · have hne : b + BitVec.ofNat 64 (SCAL + i) ≠ b + BitVec.ofNat 64 (SCAL + k) :=
        fun he => Offset.disjoint b (d := SCAL + i) (n := 1) (e := SCAL + k) (k := 1)
          (by omega_using [hik]) (by simp only [SCAL]; omega_using [hk, hi]) (by simp only [SCAL]; omega_using [hk]) _
          (Region.contains_self _ _) (he ▸ Region.contains_self _ _)
      rw [ite_eq_right hne]
      exact ct i (by omega_using [hi, hik])

/-! ## The start -/

/-- A conditional swap of two slots a doubleword at a time, by the mask `0 - sw` in `t0`. -/
theorem cswapSlot64_ok {b : Addr} {s : State} (hc : Ctx8 b s) {sw : Nat} (hsw : sw ≤ 1)
    (h0 : s.gpr .t0 = 0 - BitVec.ofNat 64 sw) (a c : Slot) (hac : a ≠ c) :
    WP isa (.block (Impl.X25519.RISCV64.R64.cswap (offset a) (offset c))) s fun t =>
      Rest [.a2, .a4, .a5] s t ∧ Frame [FA b] s.mem t.mem ∧
      env t.mem b a = sel sw (env s.mem b a) (env s.mem b c) ∧ env t.mem b c = sel sw (env s.mem b c) (env s.mem b a) ∧
      ∀ i : Slot, i ≠ a → i ≠ c → env t.mem b i = env s.mem b i := by
  have ha := slot_range a
  have hc' := slot_range c
  have hsep : offset a + 32 ≤ offset c ∨ offset c + 32 ≤ offset a := by
    have : a.val ≠ c.val := fun e => hac (Fin.ext e)
    simp only [offset]; omega_arith
  obtain selV64 : ∀ {m m' : Mem} {x y : Nat}, (∀ j < 4, X448.RISCV64.R64.ew m' b x j =
      sel sw (X448.RISCV64.R64.ew m b x j) (X448.RISCV64.R64.ew m b y j)) → V m' b x = sel sw (V m b x) (V m b y) :=
    fun {m m' x y} h => by
      rw [R64.V_eq4, R64.V_eq4, R64.V_eq4]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsw with rfl | rfl
      · exact R64.val4_congr fun j hj => by rw [h j hj]; rfl
      · exact R64.val4_congr fun j hj => by rw [h j hj]; rfl
  refine WP.mono (R64.cswap_ok (by omega_arith) (by omega_arith) hsep (by simp only [offset]; omega_using [])
    (by simp only [offset]; omega_using []) hc.ctx hsw h0) fun t ht => ⟨ht.rest, ?_, ?_, ?_, fun i hia hic => ?_⟩
  · refine ht.frame.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Offset.sub _ (by omega_arith) (by omega_arith)
    · exact Offset.sub _ (by omega_arith) (by omega_arith)
  · unfold env FS; rw [selV64 ht.lx, sel_toFe]
  · unfold env FS; rw [selV64 ht.ly, sel_toFe]
  · have hi := slot_range i
    have h1 : i.val ≠ a.val := fun e => hia (Fin.ext e)
    have h2 : i.val ≠ c.val := fun e => hic (Fin.ext e)
    refine env_keep ht.frame i fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Offset.disjoint _ (by simp only [offset] at *; omega_arith) (by omega_arith) (by omega_arith)
    · exact Offset.disjoint _ (by simp only [offset] at *; omega_arith) (by omega_arith) (by omega_arith)

/-- The two starts and zero, in slots 0–3, 17–20 and 21. -/
theorem initOps_eval (e : Env) (p q : Spec.Ed25519.Point) :
    point (evalOps (([.const 21 0] : List FieldOp) ++ constPointOps p ++
      ([.const 17 q.X, .const 18 q.Y, .const 19 q.Z, .const 20 q.T] : List FieldOp)) e) 0 1 2 3 = p ∧
    point (evalOps (([.const 21 0] : List FieldOp) ++ constPointOps p ++
      ([.const 17 q.X, .const 18 q.Y, .const 19 q.Z, .const 20 q.T] : List FieldOp)) e) 17 18 19 20 = q ∧
    evalOps (([.const 21 0] : List FieldOp) ++ constPointOps p ++
      ([.const 17 q.X, .const 18 q.Y, .const 19 q.Z, .const 20 q.T] : List FieldOp)) e 21 = 0 := ⟨rfl, rfl, rfl⟩

/-- A doubleword of zero writes a zero byte at its address. -/
theorem byte_writeW_zero (m : Mem) (a : Addr) : (m.writeW a (0 : BitVec 64)) a = 0 := by
  obtain e := Mem.extractLsb'_read (m.writeW a (0 : BitVec 64)) a (n := 8) (j := 0) (by decide)
  rw [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at e
  refine e.symm.trans ?_
  show ((m.writeW a (0 : BitVec 64)).readW a 64).extractLsb' (8 * 0) 8 = 0
  rw [Mem.readW_writeW_self64]
  rfl

private theorem srl7 (x : BitVec 8) : x.setWidth 64 >>> 7 = BitVec.ofNat 64 (x.toNat / 128) := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega_using []), Nat.mod_eq_of_lt (by omega_using [])]

/-- The comb's start: the two starts, zero in slot 21 and after the scalar's copy, and the start
for the scalar's bit 255 into slots 0–3. -/
theorem combInit_ok {u : State} {b : Addr} {S : Nat} (cu : Ctx8 b u) (hS : S < 2 ^ 256)
    (hc : ∀ i < 32, byteAt u.mem b (SCAL + i) = S / 256 ^ i % 256) :
    WP isa combInit u fun t => Rest fclob u t ∧ Frame [padR b, FA b] u.mem t.mem ∧ ScalOk t.mem b S ∧
      point (env t.mem b) 0 1 2 3 = Comb26.combStart (Comb26.topBit S) ∧ env t.mem b 21 = 0 := by
  have hS' : SCAL = 1152 := rfl
  rw [combInit]
  refine WP.seq (WP.mono (fieldCode_ok _ cu.ctx cu.ws) fun v ⟨kv, ev⟩ => ?_)
  obtain ⟨vp, vq, v21⟩ := initOps_eval (env u.mem b) (Comb26.combStart false) (Comb26.combStart true)
  rw [← ev] at vp vq v21
  obtain cv := cu.of_keep kv
  refine wp_li0 fun s₁ u₁ => ?_
  obtain c1 : Ctx8 b s₁ := cv.of_rest (u₁.rest (ws := [.a4]) (by decide)) (by decide)
  refine X448.RISCV64.R64.sd_ok c1.ctx (d := SCAL + 32) (by decide) (by decide) fun s₂ u₂ => ?_
  obtain m2 : s₂.mem = v.mem.writeW (b + BitVec.ofNat 64 (SCAL + 32)) 0 := by rw [u₂.mem, u₁.gpr, u₁.mem]
  obtain fv2 : Frame [padR b, FA b] u.mem s₂.mem := by
    rw [m2]
    exact frame_write (kv.frame.mono (by simp)) (by simp) _ (Region.contains_self _ _)
  obtain sc2 : ScalOk s₂.mem b S := fun i hi => by
    rcases Nat.lt_or_ge i 32 with hi' | hi'
    · rw [← hc i hi']
      unfold byteAt
      refine congrArg _ (fv2 _ fun r hr hcont => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Offset.disjoint b (d := SCAL + i) (n := 1) (e := SCAL + 32) (k := 8) (.inl (by omega_using [hi']))
          (by omega_using [hS', hi']) (by omega_using [hS']) _ (Region.contains_self _ _) hcont
      · exact Offset.disjoint b (d := SCAL + i) (n := 1) (e := 64) (k := 960) (.inr (by omega_using [hS']))
          (by omega_using [hS', hi']) (by decide) _ (Region.contains_self _ _) hcont
    · obtain e : i = 32 := by omega_using [hi, hi']
      subst e
      rw [byteAt, m2, byte_writeW_zero, Proof.Ed25519.high_zero (show S < 256 ^ 32 from hS) le_rfl]
      rfl
  refine wp_lbu (a := b + BitVec.ofNat 64 (SCAL + 31)) (by decide) (by rw [u₂.gpr, c1.a3])
    ((c1.of_rest (u₂.rest []) (by decide)).inR (by decide)) fun s₃ u₃ => wp_srl (by decide) fun s₄ u₄ =>
    wp_li0 fun s₅ u₅ => wp_sub fun s₆ u₆ => ?_
  obtain hsw : byteAt s₂.mem b (SCAL + 31) / 128 = (Comb26.topBit S).toNat := topBit_byte sc2
  obtain g6 : s₆.gpr .t0 = 0 - BitVec.ofNat 64 (Comb26.topBit S).toNat := by
    rw [u₆.gpr, u₅.gpr, u₅.other _ (by decide), u₄.gpr, u₃.gpr, srl7, ← hsw]
    rfl
  obtain r6 : Rest [.a4, .t0] v s₆ :=
    (u₁.rest (by decide)).trans ((u₂.rest _).trans ((u₃.rest (by decide)).trans ((u₄.rest (by decide)).trans
      ((u₅.rest (by decide)).trans (u₆.rest (by decide))))))
  obtain m6 : s₆.mem = s₂.mem := by rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem]
  obtain c6 : Ctx8 b s₆ := cv.of_rest r6 (by decide)
  obtain hb1 : (Comb26.topBit S).toNat ≤ 1 := Bool.toNat_le _
  obtain e6 : ∀ i : Slot, env s₆.mem b i = env v.mem b i := fun i => by
    rw [m6, m2]
    refine env_keep ((Frame.refl [padR b] v.mem).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)) i
      fun r hr => ?_
    rw [List.mem_singleton.mp hr]
    exact slot_apart i (by simp only [offset, hS']; have := i.isLt; omega_using []) (by decide)
  show WP isa (.block (Impl.X25519.RISCV64.R64.cswap (offset 0) (offset 17) ++
    (Impl.X25519.RISCV64.R64.cswap (offset 1) (offset 18) ++ (Impl.X25519.RISCV64.R64.cswap (offset 2) (offset 19) ++
    (Impl.X25519.RISCV64.R64.cswap (offset 3) (offset 20) ++ []))))) s₆ _
  refine WP.append (cswapSlot64_ok c6 hb1 g6 0 17 (by decide)) fun x₁ ⟨r₁, f₁, a₁, b₁, k₁⟩ => ?_
  obtain c₁ := c6.of_rest r₁ (by decide)
  refine WP.append (cswapSlot64_ok c₁ hb1 (by rw [r₁.gpr _ (by decide), g6]) 1 18 (by decide))
    fun x₂ ⟨r₂, f₂, a₂, b₂, k₂⟩ => ?_
  obtain c₂ := c₁.of_rest r₂ (by decide)
  refine WP.append (cswapSlot64_ok c₂ hb1 (by rw [r₂.gpr _ (by decide), r₁.gpr _ (by decide), g6]) 2 19 (by decide))
    fun x₃ ⟨r₃, f₃, a₃, b₃, k₃⟩ => ?_
  obtain c₃ := c₂.of_rest r₃ (by decide)
  refine WP.append (cswapSlot64_ok c₃ hb1 (by rw [r₃.gpr _ (by decide), r₂.gpr _ (by decide), r₁.gpr _ (by decide), g6])
    3 20 (by decide)) fun t ⟨r₄, f₄, a₄, b₄, k₄⟩ => WP.block_nil ?_
  obtain f2t : Frame [FA b] s₂.mem t.mem := by
    rw [← m6]; exact f₁.trans (f₂.trans (f₃.trans f₄))
  refine ⟨(kv.rest.mono (by decide)).trans ((r6.mono (by decide)).trans ((r₁.mono (by decide)).trans
      ((r₂.mono (by decide)).trans ((r₃.mono (by decide)).trans (r₄.mono (by decide)))))),
    fv2.trans (f2t.mono (by simp)),
    sc2.of_frame f2t fun r hr => scal_stepW b r (by rw [List.mem_singleton.mp hr]; simp), ?_, ?_⟩
  · obtain t0 : env t.mem b 0 = sel (Comb26.topBit S).toNat (env v.mem b 0) (env v.mem b 17) := by
      rw [k₄ 0 (by decide) (by decide), k₃ 0 (by decide) (by decide), k₂ 0 (by decide) (by decide), a₁,
        e6 0, e6 17]
    obtain t1 : env t.mem b 1 = sel (Comb26.topBit S).toNat (env v.mem b 1) (env v.mem b 18) := by
      rw [k₄ 1 (by decide) (by decide), k₃ 1 (by decide) (by decide), a₂, k₁ 1 (by decide) (by decide),
        k₁ 18 (by decide) (by decide), e6 1, e6 18]
    obtain t2 : env t.mem b 2 = sel (Comb26.topBit S).toNat (env v.mem b 2) (env v.mem b 19) := by
      rw [k₄ 2 (by decide) (by decide), a₃, k₂ 2 (by decide) (by decide), k₂ 19 (by decide) (by decide),
        k₁ 2 (by decide) (by decide), k₁ 19 (by decide) (by decide), e6 2, e6 19]
    obtain t3 : env t.mem b 3 = sel (Comb26.topBit S).toNat (env v.mem b 3) (env v.mem b 20) := by
      rw [a₄, k₃ 3 (by decide) (by decide), k₃ 20 (by decide) (by decide), k₂ 3 (by decide) (by decide),
        k₂ 20 (by decide) (by decide), k₁ 3 (by decide) (by decide), k₁ 20 (by decide) (by decide), e6 3, e6 20]
    cases htb : Comb26.topBit S
    · rw [← vp]
      simp only [point]
      rw [t0, t1, t2, t3, htb]
      rfl
    · rw [← vq]
      simp only [point]
      rw [t0, t1, t2, t3, htb]
      rfl
  · rw [k₄ 21 (by decide) (by decide), k₃ 21 (by decide) (by decide), k₂ 21 (by decide) (by decide),
      k₁ 21 (by decide) (by decide), e6 21]
    exact v21

/-! ## The comb -/

/-- The comb's body, for the scalar `S` whose bytes are at `SCAL`. -/
theorem combBody_ok {u : State} {b T : Addr} {S : Nat} (cuu : Ctx8 b u) (hT : TblAt u T)
    (hsym : u.syms combSym = T) (apart : (TBL T).Disjoint ⟨b, 8192⟩) (hS : S < 2 ^ 256)
    (hc : ∀ i < 32, byteAt u.mem b (SCAL + i) = S / 256 ^ i % 256) :
    WP isa combBody u fun t => Rest combR u t ∧ Frame (bodyW b) u.mem t.mem ∧
      Rep (point (env t.mem b) 0 1 2 3) ((S : ℤ) • baseAff) := by
  rw [combBody]
  refine WP.seq (WP.mono_syms (combInit_ok cuu hS hc) fun v ⟨rv, fv, sv, pv, zv⟩ syv => ?_)
  obtain cv : Ctx8 b v := cuu.of_rest rv (by decide)
  obtain hTv : TblAt v T := hT.of_frame (by rw [rv.rd, rv.wr]) fv fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact apart.sub_right (Offset.sub_base _ (by decide))
  obtain sy0 : v.syms combSym = T := by rw [syv, hsym]
  rw [combFirst]
  simp only [List.append_assoc]
  -- `s1 = 0`, table 0, and step 0's digit and entry.
  refine WP.seq (WP.append (P := fun t => Upd v t .s1 (BitVec.ofNat 64 0) ∧ t.syms = v.syms)
    (WP.mono_syms (wp_li (imm := 0) (by decide) fun t ut => WP.block_nil ut) fun t ut sy => ⟨ut, sy⟩)
    fun v₁ ⟨uv₁, sy₁⟩ => ?_)
  obtain c₁ : Ctx8 b v₁ := cv.of_rest (uv₁.rest (ws := [.s1]) (by decide)) (by decide)
  refine WP.append (WP.mono_syms (combTableAddr_ok (T := T) (k := 0) (by decide) uv₁.gpr (by rw [sy₁, sy0]))
    fun v₂ h₂ sy₂ => And.intro h₂ sy₂) fun v₂ ⟨⟨g₂, r₂, m₂, _⟩, sy₂⟩ => ?_
  obtain c₂ : Ctx8 b v₂ := c₁.of_rest r₂ (by decide)
  refine WP.append (WP.mono_syms (combDigit_ok c₂ (n := 0) (by decide)
    (by rw [r₂.gpr _ (by decide), uv₁.gpr])) fun v₃ h₃ sy₃ => And.intro h₃ sy₃)
    fun v₃ ⟨⟨r₃, f₃, sgn₃, idf₃, reg₃, msk₃⟩, sy₃⟩ => ?_
  obtain x0 : digAt v₂.mem b 0 = Comb26.nib S (chunk 0) := by
    rw [m₂, uv₁.mem]; exact digAt_eq sv (by decide)
  rw [x0] at sgn₃ idf₃ reg₃ msk₃
  obtain c₃ : Ctx8 b v₃ := c₂.of_rest r₃ (by decide)
  obtain fv₃ : Frame (stepW b) v.mem v₃.mem := by
    rw [← uv₁.mem, ← m₂]
    exact f₃.mono (by simp)
  obtain hT₃ : TblAt v₃ T := hTv.of_frame (by rw [r₃.rd, r₃.wr, r₂.rd, r₂.wr, uv₁.rd, uv₁.wr])
    fv₃ (tbl_stepW apart)
  obtain hsel : SelCtx b T (tIdx 0) (Comb26.mag (Comb26.nib S (chunk 0))) v₃ :=
    ⟨c₃, by rw [r₃.gpr _ (by decide), g₂], reg₃, msk₃, idf₃, hT₃, apart⟩
  refine WP.append (WP.mono_syms (combSelect_ok hsel (by decide)) fun v₄ h₄ sy₄ => And.intro h₄ sy₄)
    fun v₄ ⟨⟨r₄, f₄, l₄⟩, sy₄⟩ => ?_
  obtain c₄ : Ctx8 b v₄ := c₃.of_rest r₄ (by decide)
  -- `s1 = 1` and table 1.
  refine WP.append (P := fun t => Upd v₄ t .s1 (BitVec.ofNat 64 1) ∧ t.syms = v₄.syms)
    (WP.mono_syms (wp_li (imm := 1) (by decide) fun t ut => WP.block_nil ut) fun t ut sy => ⟨ut, sy⟩)
    fun v₅ ⟨uv₅, sy₅⟩ => ?_
  obtain c₅ : Ctx8 b v₅ := c₄.of_rest (uv₅.rest (ws := [.s1]) (by decide)) (by decide)
  refine WP.mono_syms (combTableAddr_ok (T := T) (k := 1) (by decide) uv₅.gpr
    (by rw [sy₅, sy₄, sy₃, sy₂, sy₁, sy0])) fun v₆ ⟨g₆, r₆, m₆, _⟩ sy₆ => ?_
  obtain c₆ : Ctx8 b v₆ := c₅.of_rest r₆ (by decide)
  obtain fsel : Frame [FA b] v₃.mem v₄.mem :=
    f₄.sub fun r hr => ⟨FA b, List.mem_singleton_self _, by
      rw [List.mem_singleton.mp hr]; exact Offset.sub _ (by decide) (by decide)⟩
  obtain m₆' : v₆.mem = v₄.mem := by rw [m₆, uv₅.mem]
  obtain fv₆ : Frame (stepW b) v.mem v₆.mem := by rw [m₆']; exact fv₃.trans (fsel.mono (by simp))
  obtain e₆ : ∀ sl : Slot, (sl.val < 4 ∨ 7 ≤ sl.val) → env v₆.mem b sl = env v.mem b sl := fun sl hs => by
    rw [m₆', sel_slots f₄ sl hs, env_digit f₃, m₂, uv₁.mem]
  obtain I : CombInv v b T S 1 v₆ := by
    refine ⟨by decide, by decide, c₆, by rw [r₆.gpr _ (by decide), uv₅.gpr], by rw [g₆],
      by rw [sy₆, sy₅, sy₄, sy₃, sy₂, sy₁, sy0], by rw [e₆ 21 (.inr (by decide))]; exact zv, ?_,
      fun _ c hc sl hs => ?_, fun _ => ?_,
      ((uv₁.rest (by decide)).trans ((r₂.mono (by decide)).trans ((r₃.mono (by decide)).trans
        ((r₄.mono (by decide)).trans ((uv₅.rest (by decide)).trans (r₆.mono (by decide))))))),
      fv₆, sv.of_frame fv₆ (scal_stepW b)⟩
    · obtain p6 : point (env v₆.mem b) 0 1 2 3 = point (env v.mem b) 0 1 2 3 := by
        simp only [point]
        rw [e₆ 0 (.inl (by decide)), e₆ 1 (.inl (by decide)), e₆ 2 (.inl (by decide)), e₆ 3 (.inl (by decide))]
      rw [p6, pv, show 1 - 1 = 0 from rfl, accV, ite_eq_left (by decide)]
      simpa only [Comb26.oddSumZ, add_zero, natCast_zsmul] using Comb26.combStart_ok (Comb26.topBit S)
    · rw [m₆']
      obtain nl : Comb26.nib S (chunk 0) < 32 := Nat.mod_lt _ (by decide)
      exact sel_env (by decide) (mag_le nl) l₄ sl c hc hs
    · rw [m₆', rdw_keep fsel (by
        simp only [List.mem_singleton, forall_eq]; exact Offset.disjoint _ (by decide) (by decide) (by decide))]
      exact sgn₃
  refine WP.mono (combSteps_ok ⟨hTv, apart⟩ I (by decide)) fun t ht => ⟨rv.mono (by decide) |>.trans ht.rest,
    fv.mono (by simp) |>.trans (ht.frame.mono (by simp)), ?_⟩
  rw [← accV_51 hS]
  exact ht.acc

/-! ## The function -/

theorem wp_call_ra {name : String} {c : Prog isa} {s : State} {Q : State → Prop}
    (h : WP isa c s.callEntry fun t => t.gpr .ra = s.callEntry.gpr .ra ∧ Q t) : WP isa (.call name c) s Q := by
  obtain ⟨tr, t, he, hra, hq⟩ := h
  exact ⟨_, t, Exec.call (call_callEntry s) he (by simp only [isa, ret, hra, ite_true]), hq⟩

theorem State.callEntry_rest (s : State) : Rest fclob s s.callEntry :=
  ⟨fun r hr => State.callEntry_gpr _ (by revert hr; cases r <;> decide), rfl, rfl, rfl⟩

/-- `vg_ed25519_comb`: the comb, its return address kept at `RA`. -/
theorem combFn_ok {u : State} {b T : Addr} {S : Nat} (cuu : Ctx8 b u) (hT : TblAt u T)
    (hsym : u.syms combSym = T) (apart : (TBL T).Disjoint ⟨b, 8192⟩) (hS : S < 2 ^ 256)
    (hc : ∀ i < 32, byteAt u.mem b (SCAL + i) = S / 256 ^ i % 256) :
    WP isa combFn u fun t => Rest combR u t ∧ Frame (RAR b :: bodyW b) u.mem t.mem ∧
      Rep (point (env t.mem b) 0 1 2 3) ((S : ℤ) • baseAff) := by
  have hR : RA = 1320 := rfl
  have hS' : SCAL = 1152 := rfl
  unfold combFn
  refine wp_call_ra ?_
  obtain ce : Ctx8 b u.callEntry :=
    ⟨by rw [State.callEntry_gpr _ (by decide), cuu.a3], cuu.al, by rw [State.callEntry_wr]; exact cuu.wr⟩
  refine WP.seq (WP.of_syms (X448.RISCV64.R64.sd_ok ce.ctx (d := RA) (by decide) (by decide) fun e₂ ue₂ =>
    WP.block_nil fun sy₂ => ?_))
  obtain c2 : Ctx8 b e₂ := ce.of_rest (ue₂.rest []) (by decide)
  obtain fe₂ : Frame [RAR b] u.mem e₂.mem := by
    rw [ue₂.mem]
    exact frame_write (Frame.refl _ _) (List.mem_singleton_self _) _ (Region.contains_self _ _)
  obtain hTe : TblAt e₂ T := hT.of_frame (by rw [ue₂.rd, ue₂.wr]; rfl) fe₂ (by
    simp only [List.mem_singleton, forall_eq]; exact apart.sub_right (Offset.sub_base _ (by decide)))
  obtain lrv : e₂.mem.readW (b + BitVec.ofNat 64 RA) 64 = u.callEntry.gpr .ra := by
    rw [ue₂.mem, Mem.readW_writeW_self64]
  obtain ne : ∀ i < 32, byteAt e₂.mem b (SCAL + i) = S / 256 ^ i % 256 := fun i hi => by
    rw [← hc i hi]
    unfold byteAt
    refine congrArg _ (fe₂ _ fun r hr => ?_)
    rw [List.mem_singleton.mp hr]
    exact fun hc => Offset.disjoint b (d := SCAL + i) (n := 1) (e := RA) (k := 8) (.inl (by
      omega_using [hS', hR, hi])) (by omega_using [hS', hi]) (by decide) _ (Region.contains_self _ _) hc
  refine WP.seq (WP.mono (combBody_ok c2 hTe (by rw [sy₂]; exact hsym) apart hS ne) fun t ⟨rt, ft, pt⟩ => ?_)
  obtain ct : Ctx8 b t := c2.of_rest rt (by decide)
  obtain lrt : t.mem.readW (b + BitVec.ofNat 64 RA) 64 = u.callEntry.gpr .ra := by
    rw [rdw_keep ft (bodyW_apart b (by decide) (by decide) (by decide) (by decide)), lrv]
  refine X448.RISCV64.R64.ld_ok ct.ctx (d := RA) (by decide) (by decide) fun t₁ ut₁ =>
    WP.block_nil ⟨by rw [ut₁.gpr, lrt], ?_, ?_, ?_⟩
  · exact ((State.callEntry_rest u).mono (by decide)).trans ((ue₂.rest _).trans (rt.trans (ut₁.rest (by decide))))
  · rw [ut₁.mem]
    exact (fe₂.mono (by simp)).trans (ft.mono (by simp))
  · rw [ut₁.mem]; exact pt

/-! ## The multiplication -/

/-- What `combMultiply` writes: the scalar's copy, the return address's slot, and the body's
regions. -/
abbrev combW (b : Addr) : List Region := scalR b :: RAR b :: bodyW b

/-- The registers `combMultiply` writes. -/
abbrev stepR : List Reg := combR

theorem combMultiply_ok {s : State} {b P T : Addr} (hc : Ctx8 b s) (hp : s.gpr .s0 = P)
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
  obtain hb : ∀ i < 32, byteAt u.mem b (SCAL + i) =
      Spec.Ed25519.decodeLE (Spec.Ed25519.bytesAt s.mem P 32) / 256 ^ i % 256 := fun i hi => by
    rw [Proof.Ed25519.decodeLE_byte, byteAt, cu i hi]
    simp [Spec.Ed25519.bytesAt, List.getD_eq_getElem?_getD, hi]
  refine WP.mono (combFn_ok (hc.of_rest ru (by decide)) hTu (by rw [syu, hsym]) apart
    (Proof.Ed25519.decodeLE_lt32 s.mem P) hb)
    fun t ⟨rt, ft, pt⟩ => ⟨(ru.mono (by decide)).trans rt, (fu.mono (by simp)).trans (ft.mono (by simp)), ?_⟩
  rw [← natCast_zsmul]
  exact pt

end VG.Proof.Ed25519.RISCV64
