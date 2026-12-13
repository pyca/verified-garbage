module

public import VerifiedGarbage.Proof.Framework.Interleave
public import VerifiedGarbage.TCB.PPC64LE.Isa
import VerifiedGarbage.Proof.Framework.PPC64LE.Reduce

/-!
# PPC64LE: interleaving independent code, with loads from a table

Untrusted: everything here is checked by Lean. The PPC64LE instance of
`Proof/Framework/Interleave.lean`, for code that reads and writes memory at
one base register `b` (the `W` bytes from it) and reads a table at another,
`t` (the `T` bytes from it). Each instruction of a class (the integer
arithmetic, logic, shift and rotate instructions, and the D-form loads and
stores at `b` and loads at `t`, neither writing `b` nor `t`) has a
*footprint* (`Fp`): the general-purpose registers (by `ctorIdx`), the carry
`CA`, the bytes at offsets from `b` it may read and write, and the bytes at
offsets from `t` it may read. Two instructions whose footprints are
independent (neither writes what the other reads or writes) commute
(`exec_comm`) from the states where the table is apart from the `W` bytes at
`b` (`TabApart`), which the class's instructions keep: a load from the table
commutes with a store at `b` because no byte the one reads is one the other
writes. So any interleaving of two blocks whose footprints are independent
runs as the first block and then the second (`footprints`,
`Interleave.Footprints.indeps_of_check`, `Interleave.WP.merge`,
`Interleave.WP.weave`). Register sets and byte sets are bit masks, which the
kernel evaluates as `Nat`s.

The woven step of Ed25519's comb is the model: field code at the working
space (`r6`) and the selection of the next entry, which loads from the table
(`r16`) and stores into the working space, with no register in common.
-/

@[expose] public section

namespace VG.PPC64LE.Interleave

open VG VG.Interleave

/-- Bit `r` of a register mask. -/
def gbit (r : Reg) : Nat := 2 ^ r.ctorIdx
/-- The bytes `[off, off + n)`. -/
def range (off n : Nat) : Nat := (2 ^ n - 1) * 2 ^ off

/-- What an instruction may read and write: registers by `ctorIdx`, the carry
`CA`, the bytes at offsets from the base `b`, and the bytes at offsets from
the table's base `t` it reads. -/
structure Fp where
  gr : Nat
  gw : Nat
  cr : Bool
  cw : Bool
  mr : Nat
  mw : Nat
  tr : Nat
  deriving DecidableEq, Repr

def Fp.empty : Fp := ⟨0, 0, false, false, 0, 0, 0⟩

def Fp.union (a c : Fp) : Fp :=
  ⟨a.gr ||| c.gr, a.gw ||| c.gw, a.cr || c.cr, a.cw || c.cw, a.mr ||| c.mr, a.mw ||| c.mw, a.tr ||| c.tr⟩

/-- Neither writes what the other reads or writes. A load from the table
needs nothing of the other's stores: the class keeps them apart. -/
def Fp.indep (a c : Fp) : Bool :=
  (a.gw &&& (c.gr ||| c.gw)) == 0 && (c.gw &&& a.gr) == 0 &&
  !(a.cw && (c.cr || c.cw)) && !(c.cw && a.cr) &&
  (a.mw &&& (c.mr ||| c.mw)) == 0 && (c.mw &&& a.mr) == 0

section
variable (b t : Reg) (W T : Nat)

def regFp (r w : Nat) : Fp := ⟨r, w, false, false, 0, 0, 0⟩
def carryFp (r w : Nat) (cr : Bool) : Fp := ⟨r, w, cr, true, 0, 0, 0⟩

/-- A load of `n` bytes at `off` from `x` into `d`: at the base, or from the table. -/
def loadFp (d x : Reg) (off n : Nat) : Option Fp :=
  if x = b ∧ off < 2 ^ 15 ∧ off + n ≤ W then some ⟨gbit b, gbit d, false, false, range off n, 0, 0⟩
  else if x = t ∧ off < 2 ^ 15 ∧ off + n ≤ T then some ⟨gbit t, gbit d, false, false, 0, 0, range off n⟩
  else none

/-- A store of `n` bytes of `r` at `off` from `x`: at the base only. -/
def storeFp (r x : Reg) (off n : Nat) : Option Fp :=
  if x = b ∧ off < 2 ^ 15 ∧ off + n ≤ W then some ⟨gbit b ||| gbit r, 0, false, false, 0, range off n, 0⟩
  else none

/-- The footprint of an instruction of the class, before the bases are
excluded from its writes. -/
def fp0 : Instr → Option Fp
  | .add d n m | .sub d n m | .mul d n m | .mulhu d n m | .logic _ d n m =>
    some (regFp (gbit n ||| gbit m) (gbit d))
  | .addc d n m | .subc d n m => some (carryFp (gbit n ||| gbit m) (gbit d) false)
  | .adde d n m | .sube d n m => some (carryFp (gbit n ||| gbit m) (gbit d) true)
  | .addze d n => some (carryFp (gbit n) (gbit d) true)
  | .addi d n _ | .subi d n _ | .ori d n _ | .oris d n _ | .xori d n _ | .xoris d n _
  | .rotr _ d n _ | .lsr _ d n _ | .lsl d n _ => some (regFp (gbit n) (gbit d))
  | .li d _ | .lis d _ => some (regFp 0 (gbit d))
  | .load sz d x off => loadFp b t W T d x off sz.bytes
  | .lbz d x off => loadFp b t W T d x off 1
  | .store sz r x off => storeFp b W r x off sz.bytes
  | .stb r x off => storeFp b W r x off 1
  | _ => none

/-- The footprint of an instruction of the class, `none` for any other: an
instruction of `fp0` that writes neither base. -/
def fp (i : Instr) : Option Fp :=
  match fp0 b t W T i with
  | some F => if F.gw &&& (gbit b ||| gbit t) = 0 then some F else none
  | none => none

/-- The `T` bytes at `t` are apart from the `W` bytes at `b`. -/
def TabApart (s : State) : Prop :=
  ∀ o < W, ∀ o' < T, s.gpr b + BitVec.ofNat 64 o ≠ s.gpr t + BitVec.ofNat 64 o'

end

/-! ## What a footprint promises -/

section
variable {b t : Reg} {W T : Nat}

/-- `s` and `s'` agree on what `F` reads (and on the bases and the regions). -/
structure Reads (b t : Reg) (F : Fp) (s s' : State) : Prop where
  gpr : ∀ r : Reg, F.gr.testBit r.ctorIdx → s.gpr r = s'.gpr r
  c : F.cr → s.ca = s'.ca
  bb : s.gpr b = s'.gpr b
  bt : s.gpr t = s'.gpr t
  mem : ∀ o, F.mr.testBit o → s.mem (s.gpr b + BitVec.ofNat 64 o) = s'.mem (s.gpr b + BitVec.ofNat 64 o)
  tmem : ∀ o, F.tr.testBit o → s.mem (s.gpr t + BitVec.ofNat 64 o) = s'.mem (s.gpr t + BitVec.ofNat 64 o)
  rd : s.rd = s'.rd
  wr : s.wr = s'.wr

/-- `s` and `s'` agree on what `F` writes. -/
structure Writes (b : Reg) (F : Fp) (s s' : State) : Prop where
  gpr : ∀ r : Reg, F.gw.testBit r.ctorIdx → s.gpr r = s'.gpr r
  c : F.cw → s.ca = s'.ca
  mem : ∀ o, F.mw.testBit o → s.mem (s.gpr b + BitVec.ofNat 64 o) = s'.mem (s.gpr b + BitVec.ofNat 64 o)

/-- `s'` is `s` but for what `F` writes. -/
structure Frame (b : Reg) (F : Fp) (s s' : State) : Prop where
  gpr : ∀ r : Reg, F.gw.testBit r.ctorIdx = false → s'.gpr r = s.gpr r
  c : F.cw = false → s'.ca = s.ca
  mem : ∀ a, (∀ o, F.mw.testBit o → a ≠ s.gpr b + BitVec.ofNat 64 o) → s'.mem a = s.mem a
  vpr : s'.vpr = s.vpr
  fsr : s'.fsr = s.fsr
  lr : s'.lr = s.lr
  sp : s'.sp = s.sp
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  unknowns : s'.unknowns = s.unknowns
  undef : s'.undef = s.undef
  syms : s'.syms = s.syms

/-! ## Bits -/

theorem ctorIdx_inj {a c : Reg} (h : a.ctorIdx = c.ctorIdx) : a = c := by
  cases a <;> cases c <;> first | rfl | exact absurd h (by decide)

@[simp] theorem testBit_gbit (r q : Reg) : (gbit r).testBit q.ctorIdx = decide (q = r) := by
  rw [gbit, Nat.testBit_two_pow]
  by_cases h : q = r
  · subst h; simp
  · simp only [h, decide_false, decide_eq_false_iff_not]
    exact fun e => h (ctorIdx_inj e.symm)

theorem testBit_range (off n o : Nat) : (range off n).testBit o = decide (off ≤ o ∧ o < off + n) := by
  rw [range, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases h : off ≤ o
  · have : o - off < n ↔ o < off + n := by omega
    simp [h, this]
  · simp [h]

theorem only_gbit {d r : Reg} (h : (gbit d).testBit r.ctorIdx = true) : r = d := by simpa using h

theorem testBit_or_left {a c i : Nat} (h : a.testBit i = true) : (a ||| c).testBit i = true := by
  simp [Nat.testBit_or, h]

theorem testBit_or_right {a c i : Nat} (h : c.testBit i = true) : (a ||| c).testBit i = true := by
  simp [Nat.testBit_or, h]

theorem testBit_range_add {o n k : Nat} (hk : k < n) : (range o n).testBit (o + k) = true := by
  simp [testBit_range]; omega

/-! ## States and memory -/

theorem state_ext {s s' : State} (hg : s.gpr = s'.gpr) (hv : s.vpr = s'.vpr) (hf : s.fsr = s'.fsr)
    (hl : s.lr = s'.lr) (hsp : s.sp = s'.sp) (hm : s.mem = s'.mem) (hrd : s.rd = s'.rd) (hwr : s.wr = s'.wr)
    (hu : s.unknowns = s'.unknowns) (hud : s.undef = s'.undef) (hsy : s.syms = s'.syms) (hc : s.ca = s'.ca) :
    s = s' := by
  cases s; cases s'
  simp only at hg hv hf hl hsp hm hrd hwr hu hud hsy hc
  subst hg hv hf hl hsp hm hrd hwr hu hud hsy hc; rfl

theorem read_congr {m m' : Mem} {a : Addr} {n : Nat}
    (h : ∀ k < n, m (a + BitVec.ofNat 64 k) = m' (a + BitVec.ofNat 64 k)) : m.read a n = m'.read a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.read]
    have h0 := h 0 (by omega)
    simp only [BitVec.add_zero] at h0
    rw [h0, ih fun k hk => by
      have := h (k + 1) (by omega)
      rwa [show a + BitVec.ofNat 64 (k + 1) = a + 1 + BitVec.ofNat 64 k by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega] at this]

theorem write_frame (m : Mem) (a : Addr) (n : Nat) (v : BitVec (8 * n)) (x : Addr)
    (h : ∀ k < n, x ≠ a + BitVec.ofNat 64 k) : m.write a n v x = m x := by
  simp only [Mem.write]
  rw [ite_eq_right_iff.mpr fun hk => absurd (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq,
    BitVec.add_comm, BitVec.sub_add_cancel]) (h _ hk)]

theorem write_at (m : Mem) (a : Addr) (n : Nat) (v : BitVec (8 * n)) {k : Nat} (hk : k < n) (hn : n < 2 ^ 64) :
    m.write a n v (a + BitVec.ofNat 64 k) = v.extractLsb' (8 * k) 8 := by
  simp only [Mem.write]
  rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    ite_eq_left_iff.mpr fun h => absurd hk h]

theorem addr_ne {a : Addr} {o o' : Nat} (h : o ≠ o') (ho : o < 2 ^ 64) (ho' : o' < 2 ^ 64) :
    a + BitVec.ofNat 64 o ≠ a + BitVec.ofNat 64 o' := by
  intro e
  have e' : BitVec.ofNat 64 o = BitVec.ofNat 64 o' := by
    have := congrArg (fun x => x - a) e
    simpa only [BitVec.add_comm a, BitVec.add_sub_cancel] using this
  have := congrArg BitVec.toNat e'
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt ho'] at this
  exact h this

/-! ## The class's footprints -/

theorem fp_spec {i : Instr} {F : Fp} (h : fp b t W T i = some F) :
    fp0 b t W T i = some F ∧ F.gw.testBit b.ctorIdx = false ∧ F.gw.testBit t.ctorIdx = false := by
  unfold fp at h
  cases e : fp0 b t W T i with
  | none => rw [e] at h; cases h
  | some G =>
    rw [e] at h
    simp only at h
    split at h
    · rename_i hz
      cases h
      have hb := congrArg (·.testBit b.ctorIdx) hz
      have ht := congrArg (·.testBit t.ctorIdx) hz
      simp only [Nat.testBit_and, Nat.testBit_or, testBit_gbit, decide_true, Bool.true_or,
        Bool.or_true, Bool.and_true, Nat.zero_testBit] at hb ht
      exact ⟨rfl, hb, ht⟩
    · cases h

/-- What the footprint of a load says. -/
theorem loadFp_spec {d x : Reg} {off n : Nat} {F : Fp} (h : loadFp b t W T d x off n = some F) :
    (x = b ∧ off < 2 ^ 15 ∧ off + n ≤ W ∧ F = ⟨gbit b, gbit d, false, false, range off n, 0, 0⟩) ∨
    (x = t ∧ off < 2 ^ 15 ∧ off + n ≤ T ∧ F = ⟨gbit t, gbit d, false, false, 0, 0, range off n⟩) := by
  unfold loadFp at h
  split at h
  · rename_i hc; cases h; exact .inl ⟨hc.1, hc.2.1, hc.2.2, rfl⟩
  · split at h
    · rename_i hc; cases h; exact .inr ⟨hc.1, hc.2.1, hc.2.2, rfl⟩
    · cases h

theorem storeFp_spec {r x : Reg} {off n : Nat} {F : Fp} (h : storeFp b W r x off n = some F) :
    x = b ∧ off < 2 ^ 15 ∧ off + n ≤ W ∧ F = ⟨gbit b ||| gbit r, 0, false, false, 0, range off n, 0⟩ := by
  unfold storeFp at h
  split at h
  · rename_i hc; cases h; exact ⟨hc.1, hc.2.1, hc.2.2, rfl⟩
  · cases h

/-- The bytes a footprint of the class reads and writes at `b` are below `W`,
and those it reads at `t` below `T`; all are below `2 ^ 15 + 8`. -/
structure Bounded (W T : Nat) (F : Fp) : Prop where
  mr : ∀ o, F.mr.testBit o = true → o < W ∧ o < 2 ^ 15 + 8
  mw : ∀ o, F.mw.testBit o = true → o < W ∧ o < 2 ^ 15 + 8
  tr : ∀ o, F.tr.testBit o = true → o < T ∧ o < 2 ^ 15 + 8

theorem bounded_regFp {r w : Nat} : Bounded W T (regFp r w) :=
  ⟨fun _ h => by simp [regFp] at h, fun _ h => by simp [regFp] at h, fun _ h => by simp [regFp] at h⟩

theorem bounded_carryFp {r w : Nat} {c : Bool} : Bounded W T (carryFp r w c) :=
  ⟨fun _ h => by simp [carryFp] at h, fun _ h => by simp [carryFp] at h, fun _ h => by simp [carryFp] at h⟩

theorem bounded_loadFp {d x : Reg} {off n : Nat} {F : Fp} (hn : n ≤ 8) (h : loadFp b t W T d x off n = some F) :
    Bounded W T F := by
  rcases loadFp_spec h with ⟨-, h1, h2, rfl⟩ | ⟨-, h1, h2, rfl⟩
  · exact ⟨fun o ho => by simp [testBit_range] at ho; omega, fun _ h => by simp at h,
      fun _ h => by simp at h⟩
  · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h,
      fun o ho => by simp [testBit_range] at ho; omega⟩

theorem bounded_storeFp {r x : Reg} {off n : Nat} {F : Fp} (hn : n ≤ 8) (h : storeFp b W r x off n = some F) :
    Bounded W T F := by
  obtain ⟨-, h1, h2, rfl⟩ := storeFp_spec h
  exact ⟨fun _ h => by simp at h, fun o ho => by simp [testBit_range] at ho; omega, fun _ h => by simp at h⟩

theorem bounded {i : Instr} {F : Fp} (h : fp0 b t W T i = some F) : Bounded W T F := by
  cases i <;> simp only [fp0, reduceCtorEq, Option.some.injEq] at h
  all_goals first
    | (subst h; first | exact bounded_regFp | exact bounded_carryFp)
    | exact bounded_loadFp (by decide) h
    | exact bounded_loadFp (by rename_i sz _ _ _; cases sz <;> decide) h
    | exact bounded_storeFp (by decide) h
    | exact bounded_storeFp (by rename_i sz _ _ _; cases sz <;> decide) h

/-! ## Frames of the instructions' effects -/

theorem Frame.write {F : Fp} {s : State} (d : Reg) (v : BitVec 64)
    (hd : F.gw.testBit d.ctorIdx = true) : Frame b F s (s.write d v) where
  gpr r hr := by
    have : r ≠ d := fun e => by rw [e, hd] at hr; exact Bool.noConfusion hr
    simp only [State.write, this, ite_false]
  c _ := rfl
  mem _ _ := rfl
  vpr := rfl
  fsr := rfl
  lr := rfl
  sp := rfl
  rd := rfl
  wr := rfl
  unknowns := rfl
  undef := rfl
  syms := rfl

theorem Frame.writeCarry {F : Fp} {s : State} (d : Reg) (v : Nat)
    (hd : F.gw.testBit d.ctorIdx = true) (hc : F.cw = true) : Frame b F s (s.writeCarry d v) where
  gpr r hr := by
    have : r ≠ d := fun e => by rw [e, hd] at hr; exact Bool.noConfusion hr
    simp only [State.writeCarry, State.write, this, ite_false]
  c h := by rw [hc] at h; exact Bool.noConfusion h
  mem _ _ := rfl
  vpr := rfl
  fsr := rfl
  lr := rfl
  sp := rfl
  rd := rfl
  wr := rfl
  unknowns := rfl
  undef := rfl
  syms := rfl

theorem Frame.store {F : Fp} {s : State} {o n : Nat} (v : BitVec (8 * n))
    (hm : ∀ k, k < n → F.mw.testBit (o + k) = true) :
    Frame b F s { s with mem := s.mem.write (s.gpr b + BitVec.ofNat 64 o) n v } where
  gpr _ _ := rfl
  c _ := rfl
  mem a ha := write_frame _ _ _ _ _ fun k hk e => ha (o + k) (hm k hk)
    (by rw [e, BitVec.add_assoc, BitVec.ofNat_add])
  vpr := rfl
  fsr := rfl
  lr := rfl
  sp := rfl
  rd := rfl
  wr := rfl
  unknowns := rfl
  undef := rfl
  syms := rfl

theorem Frame.load {F : Fp} {s s' : State} {x d : Reg} {n off : Nat} (hd : F.gw.testBit d.ctorIdx = true)
    (he : ((addr s n x off).bind fun a => (s.load a n).map fun v => s.write d (v.setWidth 64)) = some s') :
    Frame b F s s' := by
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
  obtain ⟨_, _, _, _, rfl⟩ := he
  exact Frame.write _ _ hd

theorem Frame.storeAt {F : Fp} {s s' : State} {n off : Nat} {v : BitVec (8 * n)}
    (hm : ∀ k, k < n → F.mw.testBit (off + k) = true)
    (he : ((addr s n b off).bind fun a => s.store a n v) = some s') : Frame b F s s' := by
  simp only [Option.bind_eq_some_iff, addr] at he
  obtain ⟨a, ha, hs⟩ := he
  split at ha
  · cases ha
    simp only [State.store] at hs
    split at hs
    · cases hs; exact Frame.store _ hm
    · cases hs
  · cases ha

theorem frame {i : Instr} {F : Fp} (hf : fp0 b t W T i = some F) {s s' : State} (he : exec i s = some s') :
    Frame b F s s' := by
  cases i <;> simp only [fp0, reduceCtorEq, Option.some.injEq] at hf
  all_goals first
    | (subst hf
       simp only [reduceExec] at he
       first
       | (cases he; first
          | exact Frame.write _ _ (by simp [regFp])
          | exact Frame.writeCarry _ _ (by simp [carryFp]) rfl)
       | (split at he
          · cases he; exact Frame.write _ _ (by simp [regFp])
          · cases he))
    | skip
  case load sz d x off =>
    rcases loadFp_spec hf with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;>
      exact Frame.load (d := d) (by simp) (by simpa only [reduceExec] using he)
  case lbz d x off =>
    rcases loadFp_spec hf with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;>
      exact Frame.load (d := d) (by simp) (by simpa only [reduceExec] using he)
  case store sz r x off =>
    obtain ⟨rfl, -, -, rfl⟩ := storeFp_spec hf
    exact Frame.storeAt (fun k hk => testBit_range_add hk) (by simpa only [reduceExec] using he)
  case stb r x off =>
    obtain ⟨rfl, -, -, rfl⟩ := storeFp_spec hf
    exact Frame.storeAt (fun k hk => testBit_range_add hk) (by simpa only [reduceExec] using he)

/-! ## Reads determine writes -/

theorem Reads.symm {F : Fp} {s s' : State} (h : Reads b t F s s') : Reads b t F s' s where
  gpr r hr := (h.gpr r hr).symm
  c hc := (h.c hc).symm
  bb := h.bb.symm
  bt := h.bt.symm
  mem o ho := by rw [← h.bb]; exact (h.mem o ho).symm
  tmem o ho := by rw [← h.bt]; exact (h.tmem o ho).symm
  rd := h.rd.symm
  wr := h.wr.symm

/-- What two runs of a footprint's instruction from states that agree on its reads share. -/
def Det (b t : Reg) (i : Instr) (F : Fp) : Prop :=
  ∀ s s', Reads b t F s s' → ∀ u, exec i s = some u → ∃ u', exec i s' = some u' ∧ Writes b F u u'

theorem Writes.write {F : Fp} {s s' : State} (d : Reg) (v : BitVec 64)
    (hF : ∀ r : Reg, F.gw.testBit r.ctorIdx → r = d) (hc : F.cw = false) (hm : F.mw = 0) :
    Writes b F (s.write d v) (s'.write d v) where
  gpr r hr := by rw [hF r hr]; simp only [State.write, ite_true]
  c h := by rw [hc] at h; exact Bool.noConfusion h
  mem o ho := by rw [hm] at ho; simp at ho

theorem Writes.writeCarry {F : Fp} {s s' : State} (d : Reg) (v : Nat)
    (hF : ∀ r : Reg, F.gw.testBit r.ctorIdx → r = d) (hm : F.mw = 0) :
    Writes b F (s.writeCarry d v) (s'.writeCarry d v) where
  gpr r hr := by rw [hF r hr]; simp only [State.writeCarry, State.write, ite_true]
  c _ := rfl
  mem o ho := by rw [hm] at ho; simp at ho

theorem read_eq {s s' : State} {x : Reg} {M : Nat}
    (hx : s.gpr x = s'.gpr x)
    (hmem : ∀ o, M.testBit o → s.mem (s.gpr x + BitVec.ofNat 64 o) = s'.mem (s.gpr x + BitVec.ofNat 64 o))
    {o n : Nat} (hr : ∀ k, k < n → M.testBit (o + k) = true) :
    s.mem.read (s.gpr x + BitVec.ofNat 64 o) n = s'.mem.read (s'.gpr x + BitVec.ofNat 64 o) n := by
  rw [← hx]
  refine read_congr fun k hk => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hmem _ (hr k hk)

theorem load_det {s s' u : State} {x d : Reg} {n off : Nat}
    (hx : s.gpr x = s'.gpr x) (hrd : s.rd = s'.rd) (hwr : s.wr = s'.wr)
    (hv : s.mem.read (s.gpr x + BitVec.ofNat 64 off) n = s'.mem.read (s'.gpr x + BitVec.ofNat 64 off) n)
    (he : ((addr s n x off).bind fun a => (s.load a n).map fun v => s.write d (v.setWidth 64)) = some u) :
    ∃ v, ((addr s' n x off).bind fun a => (s'.load a n).map fun v => s'.write d (v.setWidth 64)) =
      some (s'.write d v) ∧ u = s.write d v := by
  simp only [addr] at he ⊢
  split at he
  · rename_i hc
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    simp only [Option.bind_some, State.load, Option.map_eq_some_iff] at he ⊢
    split at he
    · rename_i hin
      obtain ⟨_, he, rfl⟩ := he
      cases he
      refine ⟨_, ?_, rfl⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [← hx, ← hrd, ← hwr]; exact hin)), ← hv]
      exact ⟨_, rfl, rfl⟩
    · simp at he
  · cases he

theorem store_det {F : Fp} {s s' u : State} {n off : Nat} {v : BitVec (8 * n)} (hn : n ≤ 8)
    (hb : s.gpr b = s'.gpr b) (hwr : s.wr = s'.wr) (hg : F.gw = 0) (hc : F.cw = false)
    (hm : ∀ o, F.mw.testBit o = true → off ≤ o ∧ o < off + n)
    (he : ((addr s n b off).bind fun a => s.store a n v) = some u) :
    ∃ u', ((addr s' n b off).bind fun a => s'.store a n v) = some u' ∧ Writes b F u u' := by
  simp only [addr, ← hb] at he ⊢
  split at he
  · rename_i hc'
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc')]
    simp only [Option.bind_some, State.store] at he ⊢
    split at he
    · rename_i hin
      cases he
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [← hwr]; exact hin))]
      refine ⟨_, rfl, ⟨fun r hr => by rw [hg] at hr; simp at hr, fun h => (by rw [hc] at h; cases h),
        fun o ho => ?_⟩⟩
      obtain ⟨h1, h2⟩ := hm o ho
      simp only []
      rw [show s.gpr b + BitVec.ofNat 64 o = (s.gpr b + BitVec.ofNat 64 off) + BitVec.ofNat 64 (o - off) by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' h1],
        write_at _ _ _ _ (by omega) (by omega), write_at _ _ _ _ (by omega) (by omega)]
    · cases he
  · cases he

theorem det {i : Instr} {F : Fp} (hf : fp0 b t W T i = some F) : Det b t i F := by
  intro s s' h u he
  cases i <;> simp only [fp0, reduceCtorEq, Option.some.injEq] at hf
  case add d n m | sub d n m | mul d n m | mulhu d n m =>
    subst hf
    simp only [reduceExec, Option.some.injEq] at he ⊢
    subst he
    rw [h.gpr n (by simp [regFp, Nat.testBit_or]), h.gpr m (by simp [regFp, Nat.testBit_or])]
    exact ⟨_, rfl, Writes.write _ _ (fun r hr => only_gbit hr) rfl rfl⟩
  case logic op d n m =>
    subst hf
    simp only [reduceExec, Option.some.injEq] at he ⊢
    subst he
    rw [h.gpr n (by simp [regFp, Nat.testBit_or]), h.gpr m (by simp [regFp, Nat.testBit_or])]
    exact ⟨_, rfl, Writes.write _ _ (fun r hr => only_gbit hr) rfl rfl⟩
  case addc d n m | subc d n m =>
    subst hf
    simp only [reduceExec, Option.some.injEq] at he ⊢
    subst he
    rw [h.gpr n (by simp [carryFp, Nat.testBit_or]), h.gpr m (by simp [carryFp, Nat.testBit_or])]
    exact ⟨_, rfl, Writes.writeCarry _ _ (fun r hr => only_gbit hr) rfl⟩
  case adde d n m | sube d n m =>
    subst hf
    simp only [reduceExec, Option.some.injEq] at he ⊢
    subst he
    rw [h.gpr n (by simp [carryFp, Nat.testBit_or]), h.gpr m (by simp [carryFp, Nat.testBit_or]),
      h.c rfl]
    exact ⟨_, rfl, Writes.writeCarry _ _ (fun r hr => only_gbit hr) rfl⟩
  case addze d n =>
    subst hf
    simp only [reduceExec, Option.some.injEq] at he ⊢
    subst he
    rw [h.gpr n (by simp [carryFp]), h.c rfl]
    exact ⟨_, rfl, Writes.writeCarry _ _ (fun r hr => only_gbit hr) rfl⟩
  case addi d n imm | subi d n imm =>
    subst hf
    simp only [reduceExec] at he ⊢
    rw [← h.gpr n (by simp [regFp])]
    split at he
    · rename_i hc
      cases he
      exact ⟨_, ite_eq_left_of_eq_true _ _ (eq_true hc), Writes.write _ _ (fun r hr => only_gbit hr) rfl rfl⟩
    · cases he
  case li d imm =>
    subst hf
    simp only [reduceExec] at he ⊢
    split at he
    · rename_i hc
      cases he
      exact ⟨_, ite_eq_left_of_eq_true _ _ (eq_true hc), Writes.write _ _ (fun r hr => only_gbit hr) rfl rfl⟩
    · cases he
  case lis d imm =>
    subst hf
    simp only [reduceExec, Option.some.injEq] at he ⊢
    subst he
    exact ⟨_, rfl, Writes.write _ _ (fun r hr => only_gbit hr) rfl rfl⟩
  case ori d n imm | oris d n imm | xori d n imm | xoris d n imm =>
    subst hf
    simp only [reduceExec, Option.some.injEq] at he ⊢
    subst he
    rw [h.gpr n (by simp [regFp])]
    exact ⟨_, rfl, Writes.write _ _ (fun r hr => only_gbit hr) rfl rfl⟩
  case rotr sz d n sh | lsr sz d n sh =>
    subst hf
    simp only [reduceExec, State.read] at he ⊢
    rw [← h.gpr n (by simp [regFp])]
    split at he
    · rename_i hc
      cases he
      exact ⟨_, ite_eq_left_of_eq_true _ _ (eq_true hc), Writes.write _ _ (fun r hr => only_gbit hr) rfl rfl⟩
    · cases he
  case lsl d n sh =>
    subst hf
    simp only [reduceExec] at he ⊢
    rw [← h.gpr n (by simp [regFp])]
    split at he
    · rename_i hc
      cases he
      exact ⟨_, ite_eq_left_of_eq_true _ _ (eq_true hc), Writes.write _ _ (fun r hr => only_gbit hr) rfl rfl⟩
    · cases he
  case load sz d x off =>
    simp only [reduceExec] at he ⊢
    rcases loadFp_spec hf with ⟨rfl, -, -, rfl⟩ | ⟨rfl, -, -, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := load_det h.bb h.rd h.wr (read_eq h.bb h.mem fun k hk => testBit_range_add hk) he
      exact ⟨_, hv, Writes.write _ _ (fun r hr => only_gbit hr) rfl rfl⟩
    · obtain ⟨v, hv, rfl⟩ := load_det h.bt h.rd h.wr (read_eq h.bt h.tmem fun k hk => testBit_range_add hk) he
      exact ⟨_, hv, Writes.write _ _ (fun r hr => only_gbit hr) rfl rfl⟩
  case lbz d x off =>
    simp only [reduceExec] at he ⊢
    rcases loadFp_spec hf with ⟨rfl, -, -, rfl⟩ | ⟨rfl, -, -, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := load_det h.bb h.rd h.wr (read_eq h.bb h.mem fun k hk => testBit_range_add hk) he
      exact ⟨_, hv, Writes.write _ _ (fun r hr => only_gbit hr) rfl rfl⟩
    · obtain ⟨v, hv, rfl⟩ := load_det h.bt h.rd h.wr (read_eq h.bt h.tmem fun k hk => testBit_range_add hk) he
      exact ⟨_, hv, Writes.write _ _ (fun r hr => only_gbit hr) rfl rfl⟩
  case store sz r x off =>
    obtain ⟨rfl, -, -, rfl⟩ := storeFp_spec hf
    simp only [reduceExec] at he ⊢
    rw [← h.gpr r (by simp [Nat.testBit_or])]
    exact store_det (by cases sz <;> decide) h.bb h.wr rfl rfl
      (fun o ho => by simp [testBit_range] at ho; omega) he
  case stb r x off =>
    obtain ⟨rfl, -, -, rfl⟩ := storeFp_spec hf
    simp only [reduceExec] at he ⊢
    rw [← h.gpr r (by simp [Nat.testBit_or])]
    exact store_det (by decide) h.bb h.wr rfl rfl (fun o ho => by simp [testBit_range] at ho; omega) he


/-! ## Independent instructions commute -/

theorem and_zero {a c i : Nat} (h : a &&& c = 0) (ha : a.testBit i = true) : c.testBit i = false := by
  have := congrArg (·.testBit i) h
  simp only [Nat.testBit_and, ha, Bool.true_and, Nat.zero_testBit] at this
  exact this

/-- What independence says, one location at a time. -/
structure Indep (F G : Fp) : Prop where
  gw_gr : ∀ i, F.gw.testBit i = true → G.gr.testBit i = false
  gw_gw : ∀ i, F.gw.testBit i = true → G.gw.testBit i = false
  gw_gr' : ∀ i, G.gw.testBit i = true → F.gr.testBit i = false
  cw : F.cw = true → G.cr = false ∧ G.cw = false
  cw' : G.cw = true → F.cr = false
  mw_mr : ∀ o, F.mw.testBit o = true → G.mr.testBit o = false
  mw_mw : ∀ o, F.mw.testBit o = true → G.mw.testBit o = false
  mw_mr' : ∀ o, G.mw.testBit o = true → F.mr.testBit o = false

theorem Indep.of {F G : Fp} (h : F.indep G = true) : Indep F G := by
  simp only [Fp.indep, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => and_zero h2 hi, fun hc => ?_, fun hc => ?_,
    fun o ho => ?_, fun o ho => ?_, fun o ho => and_zero h6 ho⟩
  · have := and_zero h1 hi; simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this; exact this.1
  · have := and_zero h1 hi; simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this; exact this.2
  · simp only [hc, Bool.true_and, Bool.or_eq_false_iff] at h3; exact h3
  · simp only [hc, Bool.true_and] at h4; exact h4
  · have := and_zero h5 ho; simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this; exact this.1
  · have := and_zero h5 ho; simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this; exact this.2

theorem Indep.symm {F G : Fp} (h : Indep F G) : Indep G F where
  gw_gr := h.gw_gr'
  gw_gw i hi := by
    cases e : F.gw.testBit i
    · rfl
    · rw [h.gw_gw _ e] at hi; exact Bool.noConfusion hi
  gw_gr' := h.gw_gr
  cw hc := ⟨h.cw' hc, by
    cases e : F.cw
    · rfl
    · rw [(h.cw e).2] at hc; exact Bool.noConfusion hc⟩
  cw' hc := (h.cw hc).1
  mw_mr := h.mw_mr'
  mw_mw o ho := by
    cases e : F.mw.testBit o
    · rfl
    · rw [h.mw_mw _ e] at ho; exact Bool.noConfusion ho
  mw_mr' := h.mw_mr

/-- What every footprint of the class satisfies: it writes neither base, and
its bytes are bounded (`Bounded`). -/
structure Cls (b t : Reg) (W T : Nat) (F : Fp) : Prop where
  nb : F.gw.testBit b.ctorIdx = false
  nt : F.gw.testBit t.ctorIdx = false
  bd : Bounded W T F

theorem cls {i : Instr} {F : Fp} (h : fp b t W T i = some F) : Cls b t W T F :=
  have h' := fp_spec h
  ⟨h'.2.1, h'.2.2, bounded h'.1⟩

theorem lt64 {o : Nat} (h : o < 2 ^ 15 + 8) : o < 2 ^ 64 := by omega

/-- Running an instruction keeps what an independent footprint reads, from a
state where the table is apart from the bytes at the base. -/
theorem reads_of_frame {F G : Fp} (hI : Indep F G) (cF : Cls b t W T F) (cG : Cls b t W T G)
    {s s' : State} (hs : TabApart b t W T s) (hfr : Frame b F s s') : Reads b t G s s' where
  gpr r hr := (hfr.gpr r (by
    cases e : F.gw.testBit r.ctorIdx
    · rfl
    · rw [hI.gw_gr _ e] at hr; exact Bool.noConfusion hr)).symm
  c hc := (hfr.c (by
    cases e : F.cw
    · rfl
    · rw [(hI.cw e).1] at hc; exact Bool.noConfusion hc)).symm
  bb := (hfr.gpr b cF.nb).symm
  bt := (hfr.gpr t cF.nt).symm
  mem o ho := (hfr.mem _ fun o' ho' e => by
    have hne : o ≠ o' := fun h => by rw [h, hI.mw_mr _ ho'] at ho; exact Bool.noConfusion ho
    exact addr_ne hne (lt64 (cG.bd.mr _ ho).2) (lt64 (cF.bd.mw _ ho').2) e).symm
  tmem o ho := (hfr.mem _ fun o' ho' e => hs o' (cF.bd.mw _ ho').1 o (cG.bd.tr _ ho).1 e.symm).symm
  rd := hfr.rd.symm
  wr := hfr.wr.symm

theorem tabApart_frame {F : Fp} (cF : Cls b t W T F) {s s' : State} (hfr : Frame b F s s')
    (hs : TabApart b t W T s) : TabApart b t W T s' := by
  intro o ho o' ho'
  rw [hfr.gpr b cF.nb, hfr.gpr t cF.nt]
  exact hs o ho o' ho'

theorem exec_comm {i j : Instr} {F G : Fp} (hi : fp b t W T i = some F) (hj : fp b t W T j = some G)
    (hI : Indep F G) (s : State) (hs : TabApart b t W T s) :
    (exec i s).bind (exec j) = (exec j s).bind (exec i) := by
  have cF := cls hi
  have cG := cls hj
  have hi0 := (fp_spec hi).1
  have hj0 := (fp_spec hj).1
  cases ei : exec i s with
  | none =>
    cases ej : exec j s with
    | none => rfl
    | some t1 =>
      simp only [Option.bind_none, Option.bind_some]
      cases e2 : exec i t1 with
      | none => rfl
      | some t2 =>
        obtain ⟨_, h, _⟩ := det hi0 t1 s (reads_of_frame hI.symm cG cF hs (frame hj0 ej)).symm t2 e2
        rw [ei] at h; cases h
  | some s1 =>
    cases ej : exec j s with
    | none =>
      simp only [Option.bind_none, Option.bind_some]
      cases e2 : exec j s1 with
      | none => rfl
      | some s2 =>
        obtain ⟨_, h, _⟩ := det hj0 s1 s (reads_of_frame hI cF cG hs (frame hi0 ei)).symm s2 e2
        rw [ej] at h; cases h
    | some t1 =>
      simp only [Option.bind_some]
      obtain ⟨s2, hs2, wG⟩ := det hj0 s s1 (reads_of_frame hI cF cG hs (frame hi0 ei)) t1 ej
      obtain ⟨t2, ht2, wF⟩ := det hi0 s t1 (reads_of_frame hI.symm cG cF hs (frame hj0 ej)) s1 ei
      rw [hs2, ht2]
      congr 1
      have f1 := frame hi0 ei
      have f2 := frame hj0 hs2
      have g1 := frame hj0 ej
      have g2 := frame hi0 ht2
      have x1 : s1.gpr b = s.gpr b := f1.gpr b cF.nb
      have y1 : t1.gpr b = s.gpr b := g1.gpr b cG.nb
      have y2 : t2.gpr b = s.gpr b := (g2.gpr b cF.nb).trans y1
      apply state_ext
      · funext r
        cases hF : F.gw.testBit r.ctorIdx
        · cases hG : G.gw.testBit r.ctorIdx
          · rw [f2.gpr r hG, f1.gpr r hF, g2.gpr r hF, g1.gpr r hG]
          · rw [← wG.gpr r hG, g2.gpr r hF]
        · rw [f2.gpr r (hI.gw_gw _ hF), wF.gpr r hF]
      · rw [f2.vpr, f1.vpr, g2.vpr, g1.vpr]
      · rw [f2.fsr, f1.fsr, g2.fsr, g1.fsr]
      · rw [f2.lr, f1.lr, g2.lr, g1.lr]
      · rw [f2.sp, f1.sp, g2.sp, g1.sp]
      · funext a
        by_cases hx : ∃ o, F.mw.testBit o = true ∧ a = s.gpr b + BitVec.ofNat 64 o
        · obtain ⟨o, ho, rfl⟩ := hx
          have hFG : ∀ o', G.mw.testBit o' = true → o ≠ o' := fun o' ho' h => by
            subst h; rw [hI.mw_mw _ ho] at ho'; exact Bool.noConfusion ho'
          rw [f2.mem _ fun o' ho' e => addr_ne (hFG o' ho') (lt64 (cF.bd.mw _ ho).2) (lt64 (cG.bd.mw _ ho').2)
            (by rw [e, x1]), ← x1, wF.mem o ho, x1, ← y2]
        · by_cases hy : ∃ o, G.mw.testBit o = true ∧ a = s.gpr b + BitVec.ofNat 64 o
          · obtain ⟨o, ho, rfl⟩ := hy
            have hGF : ∀ o', F.mw.testBit o' = true → o ≠ o' := fun o' ho' h => by
              subst h; rw [hI.symm.mw_mw _ ho] at ho'; exact Bool.noConfusion ho'
            rw [g2.mem _ fun o' ho' e => addr_ne (hGF o' ho') (lt64 (cG.bd.mw _ ho).2) (lt64 (cF.bd.mw _ ho').2)
              (by rw [e, y1])]
            have w := wG.mem o ho
            rw [y1] at w
            exact w.symm
          · have nF : ∀ o, F.mw.testBit o = true → a ≠ s.gpr b + BitVec.ofNat 64 o :=
              fun o ho e => hx ⟨o, ho, e⟩
            have nG : ∀ o, G.mw.testBit o = true → a ≠ s.gpr b + BitVec.ofNat 64 o :=
              fun o ho e => hy ⟨o, ho, e⟩
            rw [f2.mem a (by rw [x1]; exact nG), f1.mem a nF, g2.mem a (by rw [y1]; exact nF), g1.mem a nG]
      · rw [f2.rd, f1.rd, g2.rd, g1.rd]
      · rw [f2.wr, f1.wr, g2.wr, g1.wr]
      · rw [f2.unknowns, f1.unknowns, g2.unknowns, g1.unknowns]
      · rw [f2.undef, f1.undef, g2.undef, g1.undef]
      · rw [f2.syms, f1.syms, g2.syms, g1.syms]
      · cases hF : F.cw
        · cases hG : G.cw
          · rw [f2.c hG, f1.c hF, g2.c hF, g1.c hG]
          · rw [← wG.c hG, g2.c hF]
        · rw [f2.c (hI.cw hF).2, wF.c hF]

/-! ## The instance -/

theorem indep_union_left {A B C : Fp} (h : (A.union B).indep C = true) :
    A.indep C = true ∧ B.indep C = true := by
  simp only [Fp.indep, Fp.union, Nat.and_or_distrib_right, Nat.and_or_distrib_left, Nat.or_eq_zero_iff,
    Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  grind

theorem indep_union_right {A B C : Fp} (h : A.indep (B.union C) = true) :
    A.indep B = true ∧ A.indep C = true := by
  simp only [Fp.indep, Fp.union, Nat.and_or_distrib_right, Nat.and_or_distrib_left, Nat.or_eq_zero_iff,
    Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  grind

variable (b t W T) in
/-- The footprints of the class, for memory at the `W` bytes from `b` and the
table of `T` bytes from `t`, from states where the two are apart. -/
def footprints : Footprints isa where
  Fp := Fp
  fp := fp b t W T
  Inv := TabApart b t W T
  preserves hx _ _ hs he := tabApart_frame (cls hx) (frame (fp_spec hx).1 he) hs
  empty := .empty
  union := Fp.union
  indep := Fp.indep
  indep_union_left := indep_union_left
  indep_union_right := indep_union_right
  comm hx hy h s hs := exec_comm hx hy (Indep.of h) s hs

/-- Independent blocks of the class, woven, run as the first and then the
second, from a state where the table is apart from the bytes at the base:
independence by evaluating both blocks' footprints (`decide`). -/
theorem weave_tab {a c : List Instr}
    (hind : (((footprints b t W T).blockFp a).bind fun A =>
      ((footprints b t W T).blockFp c).map fun B => Fp.indep A B) = some true)
    {s : State} (hs : TabApart b t W T s) {Q : State → Prop}
    (h : VG.WP isa (.block a) s fun u => VG.WP isa (.block c) u Q) :
    VG.WP isa (.block (VG.Impl.Weave.weave a c)) s Q :=
  _root_.VG.Interleave.WP.weave (Footprints.indeps_of_check (P := footprints b t W T) hind) hs h

end

end VG.PPC64LE.Interleave

/-! ## Tests

A step of field code at the working space (`r6`) and a step of a selection
from the table (`r16`) into another slot of it are independent; the same
selection storing into a slot the field code reads is not, nor is one that
writes a register the field code reads. -/

namespace VG.PPC64LE.Interleave.Test

open VG.Interleave

private def fieldStep : List Instr :=
  [.load .d .r8 .r6 320, .load .d .r4 .r6 352, .addc .r8 .r8 .r4, .adde .r9 .r9 .r4, .store .d .r8 .r6 320]

private def selStep (o : Nat) (m : Reg) : List Instr :=
  [.load .d .r0 .r16 96, .logic .and .r0 .r0 .r14, .logic .or m m .r0, .store .d m .r6 o]

private def check (a c : List Instr) : Option Bool :=
  ((footprints .r6 .r16 1024 768).blockFp a).bind fun A =>
    ((footprints .r6 .r16 1024 768).blockFp c).map fun B => Fp.indep A B

example : check fieldStep (selStep 192 .r12) = some true := by decide
example : check fieldStep (selStep 352 .r12) = some false := by decide
example : check fieldStep (selStep 192 .r4) = some false := by decide
/-- A store at the table's base is outside the class. -/
example : check fieldStep [.store .d .r12 .r16 0] = none := by decide
/-- So is an instruction that writes a base. -/
example : check fieldStep [.addi .r16 .r16 768] = none := by decide

end VG.PPC64LE.Interleave.Test
