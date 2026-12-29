module

public import VerifiedGarbage.Impl.SlhDsa.AArch64.WotsSha2
public import VerifiedGarbage.Proof.SlhDsa.AArch64.Sha2Pair
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Schedule
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AArch64.Tbl
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.SlhDsa.AArch64.Blocks
import VerifiedGarbage.Proof.SlhDsa.Fld
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

-- separate module: a step's rounds are the slow part; the code around the steps is proven without them.

/-!
# SLH-DSA (SHA2) on AArch64: a step of two WOTS⁺ chains in vector registers

`msg P i j V` is the message of `F` in step `j` of chain `i`: 40 bytes `P`
that the chain shares, the chain and hash addresses, and the value `V`. A
value is in its register as `rv V`, its words most significant byte first.
`quad₀` to `quad₃` are the schedule words of its block that the code makes
from `rv V`, `i` and `j`; the first four don't depend on `j` and `V`.
`body_ok`: what a step does to the registers.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.WotsSha2

open VG VG.AArch64
open VG.Impl.SlhDsa.AArch64.WotsSha2
open VG.Impl.Sha256.AArch64.Sha2 (kName kTable)
open VG.Proof.Sha256.AArch64.Sha2
open VG.Proof.SlhDsa.Thash4Sha2
open VG.Proof.SlhDsa.AArch64.Sha2Pair (block quad_bytes Inputs ldK)
open VG.Spec.Sha256 (HashValue Block)
open VG.Spec.SlhDsa (toByte)

/-! ## The schedule words -/

/-- Byte `j` of the vector of words that is `L`, big-endian. -/
def flip (j : Nat) : Nat := 4 * (j / 4) + (3 - j % 4)

def rv (L : List Byte) : BitVec 128 := VRevOp.rev32b.eval (ofVBytes fun j => L.getD j 0)

theorem flip_lt {j : Nat} (h : j < 16) : flip j < 16 := by unfold flip; omega

theorem flip_flip : ∀ j < 16, flip (flip j) = j := by decide

theorem vbyte_rev (x : BitVec 128) {j : Nat} (h : j < 16) : vbyte (VRevOp.rev32b.eval x) j = vbyte x (flip j) := by
  rw [VRevOp.eval, vbyte_ofVBytes _ h, flip]

theorem rev_rev (x : BitVec 128) : VRevOp.rev32b.eval (VRevOp.rev32b.eval x) = x :=
  Tbl.vbyte_ext fun j h => by rw [vbyte_rev _ h, vbyte_rev _ (flip_lt h), flip_flip j h]

theorem vbyte_rv (L : List Byte) {j : Nat} (h : j < 16) : vbyte (rv L) j = L.getD (flip j) 0 := by
  rw [rv, vbyte_rev _ h, vbyte_ofVBytes _ (flip_lt h)]

/-- A quad of the block from the bytes of the vector. -/
theorem quad_flip {X : List Byte} (hx : X.length = 64) {n : Nat} (hn : n < 4) {y : BitVec 128}
    (h : ∀ j < 16, vbyte y j = tb X (16 * n + flip j)) : y = quad (block X) n := by
  rw [← rev_rev y]
  refine quad_bytes (.inl hx) hn fun j hj => ?_
  rw [vbyte_rev _ hj, h _ (flip_lt hj), flip_flip j hj]

/-- The message of step `j` of chain `i`. -/
def msg (P : List Byte) (i j : Nat) (V : List Byte) : List Byte := P ++ (toByte i 4 ++ (toByte j 4 ++ V))

/-- The chain and hash addresses, in their places in W₄…W₇. -/
def tv (i j : Nat) : BitVec 128 := ofVWords (BitVec.ofNat 32 (i * 65536)) (BitVec.ofNat 32 (j * 65536)) 0 0

def idx₁ : BitVec 128 := 0x05040b0a01000706ffff0302ffffffff
def idx₂ : BitVec 128 := 0xffffffffffffffff0d0cffff09080f0e
def delim : BitVec 128 := 0x00000000000000000000800000000000
def bits : BitVec 128 := 0x00000330000000000000000000000000

/-- TBL with one register. -/
def look (x m : BitVec 128) : BitVec 128 :=
  ofVBytes fun i => if (vbyte m i).toNat < 16 then vbyte x (vbyte m i).toNat else 0

variable {P V : List Byte} {i j : Nat}

theorem msg_len (hP : P.length = 40) (hV : V.length = 16) : (msg P i j V).length = 64 := by
  simp [msg, hP, hV, VG.Proof.SlhDsa.toByte_length]

theorem msg_P (hP : P.length = 40) {q : Nat} (h : q < 40) : (msg P i j V).getD q 0 = P.getD q 0 := by
  simp only [msg, List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left (by omega)]

theorem msg_i (hP : P.length = 40) {q : Nat} (h : q < 4) : (msg P i j V).getD (40 + q) 0 = (toByte i 4).getD q 0 := by
  simp only [msg, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), hP, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [VG.Proof.SlhDsa.toByte_length]; exact h)]

theorem msg_j (hP : P.length = 40) {q : Nat} (h : q < 4) : (msg P i j V).getD (44 + q) 0 = (toByte j 4).getD q 0 := by
  simp only [msg, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), hP, List.getElem?_append_right (by rw [VG.Proof.SlhDsa.toByte_length]; omega),
    VG.Proof.SlhDsa.toByte_length, show 44 + q - 40 - 4 = q by omega,
    List.getElem?_append_left (by rw [VG.Proof.SlhDsa.toByte_length]; exact h)]

theorem msg_V (hP : P.length = 40) {q : Nat} : (msg P i j V).getD (48 + q) 0 = V.getD q 0 := by
  simp only [msg, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), hP, List.getElem?_append_right (by rw [VG.Proof.SlhDsa.toByte_length]; omega),
    List.getElem?_append_right (by simp only [VG.Proof.SlhDsa.toByte_length]; omega)]
  simp only [VG.Proof.SlhDsa.toByte_length]
  rw [show 48 + q - 40 - 4 - 4 = q by omega]

/-- The bytes of the block's 16 to 21: the end of the chain address, and the hash address. -/
theorem tb_adrs {X : List Byte} {q : Nat} (h : q < 6) : tb X (16 + q) = X.getD (42 + q) 0 := by
  rw [tb, ite_eq_left (by omega), adrsIdx, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    show 26 + (16 + q) = 42 + q by omega]

/-- The bytes of the block that the value takes. -/
theorem tb_V (hP : P.length = 40) (hV : V.length = 16) {q : Nat} (h : q < 16) :
    tb (msg P i j V) (22 + q) = V.getD q 0 := by
  rw [tb, ite_eq_right (by omega), msg_len hP hV, ite_eq_left (by omega), show 26 + (22 + q) = 48 + q by omega, msg_V hP]

/-- `tv`'s two words apart. -/
theorem tv_or (i j : Nat) : tv i j = tv i 0 ||| tv 0 j := by
  have h (x y : BitVec 32) : ofVWords x y 0 0 = ofVWords x 0 0 0 ||| ofVWords 0 y 0 0 := by
    rw [ofVWords, ofVWords, ofVWords, BitVec.or_append, BitVec.or_append, BitVec.or_append]
    exact congr (congrArg _ (congrArg _ BitVec.zero_or.symm)) BitVec.or_zero.symm
  rw [tv, h]; simp only [tv, Nat.zero_mul]; rfl

theorem tv_byte₁ : ∀ i < 64, ∀ b < 16, vbyte (tv i 0) b = if b = 2 then (toByte i 4).getD 3 0 else 0 := by decide +kernel
theorem tv_byte₂ : ∀ j < 16, ∀ b < 16, vbyte (tv 0 j) b = if b = 6 then (toByte j 4).getD 3 0 else 0 := by decide +kernel

/-- The bytes of `tv` that are not zero are the last of the addresses. -/
theorem tv_byte (i : Nat) (hi : i < 64) (j : Nat) (hj : j < 16) (b : Nat) (hb : b < 16) : vbyte (tv i j) b =
    if b = 2 then (toByte i 4).getD 3 0 else if b = 6 then (toByte j 4).getD 3 0 else 0 := by
  rw [tv_or, show vbyte (tv i 0 ||| tv 0 j) b = vbyte (tv i 0) b ||| vbyte (tv 0 j) b from BitVec.extractLsb'_or ..,
    tv_byte₁ i hi b hb, tv_byte₂ j hj b hb]
  by_cases h : b = 2
  · subst h; exact BitVec.or_zero
  · rw [ite_eq_right h, ite_eq_right h]; exact BitVec.zero_or

theorem small_byte : ∀ i < 64, ∀ q < 3, (toByte i 4).getD q 0 = 0 := by decide +kernel

/-- Where byte `b` of `x` goes: what each byte of the two shuffles selects. -/
theorem idx₁_byte : ∀ b < 16, (vbyte idx₁ b).toNat =
    if b < 4 ∨ 6 ≤ b ∧ b < 8 then 255 else flip (16 + flip b - 22) := by decide +kernel
theorem idx₂_byte : ∀ b < 16, (vbyte idx₂ b).toNat =
    if 32 + flip b < 38 then flip (32 + flip b - 22) else 255 := by decide +kernel

theorem look_byte (x m : BitVec 128) {b : Nat} (h : b < 16) :
    vbyte (look x m) b = if (vbyte m b).toNat < 16 then vbyte x (vbyte m b).toNat else 0 := by
  rw [look, vbyte_ofVBytes _ h]

/-- The first four schedule words depend on neither the hash address nor the value. -/
theorem quad₀ (hP : P.length = 40) (hV : V.length = 16) {V' : List Byte} (hV' : V'.length = 16) (j' : Nat) :
    quad (block (msg P i j V)) 0 = quad (block (msg P i j' V')) 0 := by
  refine quad_flip (msg_len hP hV') (by decide) fun b hb => ?_
  have e : ∀ q < 16, tb (msg P i j V) q = tb (msg P i j' V') q := fun q hq => by
    have b₂ : ∀ q < 16, adrsIdx q < 44 := by decide
    simp only [tb, show q < 22 by omega, ite_true]
    rcases Nat.lt_or_ge (adrsIdx q) 40 with h | h
    · rw [msg_P hP h, msg_P hP h]
    · rw [show adrsIdx q = 40 + (adrsIdx q - 40) by omega, msg_i hP (by have := b₂ q hq; omega),
        msg_i hP (by have := b₂ q hq; omega)]
  rw [Nat.mul_zero, Nat.zero_add, ← e _ (flip_lt hb)]
  have q := quad_flip (X := msg P i j V) (n := 0) (msg_len hP hV) (by decide)
    (y := ofVBytes fun b => tb (msg P i j V) (flip b)) fun b hb => by
      rw [vbyte_ofVBytes _ hb, Nat.mul_zero, Nat.zero_add]
  rw [← q, vbyte_ofVBytes _ hb]

theorem quad₁ (hP : P.length = 40) (hV : V.length = 16) (hi : i < 64) (hj : j < 16) :
    look (rv V) idx₁ ||| tv i j = quad (block (msg P i j V)) 1 := by
  refine quad_flip (msg_len hP hV) (by decide) fun b hb => ?_
  rw [Tbl.vbyte_or, look_byte _ _ hb, tv_byte i hi j hj b hb, idx₁_byte b hb, Nat.mul_one]
  by_cases h : 6 ≤ flip b
  · have key : ∀ b < 16, 6 ≤ flip b → ¬ (b < 4 ∨ 6 ≤ b ∧ b < 8) ∧ b ≠ 2 ∧ b ≠ 6 := by decide
    obtain ⟨h₁, h₂, h₃⟩ := key b hb h
    have := flip_lt hb
    obtain ⟨q, hq⟩ : ∃ q, 16 + flip b = 22 + q := ⟨16 + flip b - 22, by omega⟩
    rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃, hq, Nat.add_sub_cancel_left,
      ite_eq_left (flip_lt (by omega)), tb_V hP hV (by omega), vbyte_rv _ (flip_lt (by omega)), flip_flip q (by omega)]
    exact BitVec.or_zero
  · have c : ∀ b < 16, ¬ 6 ≤ flip b → b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 6 ∨ b = 7 := by decide
    have ti := small_byte i hi
    have tj := small_byte j (by omega)
    rw [tb_adrs (by omega)]
    rcases c b hb h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact BitVec.or_self.trans ((msg_j hP (q := 1) (by decide)).trans (tj 1 (by decide))).symm
    · exact BitVec.or_self.trans ((msg_j hP (q := 0) (by decide)).trans (tj 0 (by decide))).symm
    · exact (BitVec.zero_or).trans (msg_i hP (q := 3) (by decide)).symm
    · exact BitVec.or_self.trans ((msg_i hP (q := 2) (by decide)).trans (ti 2 (by decide))).symm
    · exact (BitVec.zero_or).trans (msg_j hP (q := 3) (by decide)).symm
    · exact BitVec.or_self.trans ((msg_j hP (q := 2) (by decide)).trans (tj 2 (by decide))).symm

theorem quad₂ (hP : P.length = 40) (hV : V.length = 16) :
    look (rv V) idx₂ ||| delim = quad (block (msg P i j V)) 2 := by
  refine quad_flip (msg_len hP hV) (by decide) fun b hb => ?_
  have d : ∀ b < 16, vbyte delim b = if 16 * 2 + flip b = 38 then 0x80 else 0 := by decide
  rw [Tbl.vbyte_or, look_byte _ _ hb, d b hb, idx₂_byte b hb]
  have := flip_lt hb
  by_cases h : 16 * 2 + flip b < 38
  · obtain ⟨q, hq⟩ : ∃ q, 32 + flip b = 22 + q := ⟨10 + flip b, by omega⟩
    rw [ite_eq_left h, ite_eq_right (show ¬ 16 * 2 + flip b = 38 by omega), hq, Nat.add_sub_cancel_left,
      ite_eq_left (flip_lt (by omega)), tb_V hP hV (by omega),
      vbyte_rv _ (flip_lt (by omega)), flip_flip q (by omega)]
    exact BitVec.or_zero
  · rw [ite_eq_right h, ite_eq_right (show ¬ 255 < 16 by decide), tb,
      ite_eq_right (show ¬ 16 * 2 + flip b < 22 by omega), msg_len hP hV,
      ite_eq_right (show ¬ 16 * 2 + flip b < 64 - 26 by omega),
      ite_eq_left (show 16 * 2 + flip b < 64 * nbOf 64 - 8 by unfold nbOf; omega)]
    exact BitVec.zero_or

theorem quad₃ (hP : P.length = 40) (hV : V.length = 16) : bits = quad (block (msg P i j V)) 3 := by
  refine quad_flip (msg_len hP hV) (by decide) fun b hb => ?_
  rw [tb, ite_eq_right (by omega), msg_len hP hV, ite_eq_right (by omega), ite_eq_right (by omega)]
  exact (by decide : ∀ b < 16, vbyte bits b = if 16 * 3 + flip b < 64 * nbOf 64 - 8 then 0 else
    (BitVec.ofNat 64 (8 * (64 + 38))).extractLsb' (8 * (64 * nbOf 64 - 1 - (16 * 3 + flip b))) 8) b hb

/-! ## Tables -/

/-- Vector `j` of the table. -/
def conV (j : Nat) : BitVec 128 := tab.getD (2 * j + 1) 0 ++ tab.getD (2 * j) 0

theorem exec_con (r : VReg) {j : Nat} (hj : j < 7) {s : State} (h : s.gpr .x13 = s.syms tabName) :
    exec (con r j) s = some (s.setV r (conV j)) := by
  have hc : s.gpr .x13 = s.syms tabName ∧ 16 * j % 16 = 0 ∧ 16 * j < 65536 ∧ 16 * j / 8 + 2 ≤ tab.length :=
    ⟨h, by omega, by omega, by rw [show tab.length = 14 from rfl]; omega⟩
  simp only [con, exec, ite_eq_left_of_eq_true _ _ (eq_true hc)]
  rw [conV, show 16 * j / 8 = 2 * j by omega]

theorem exec_K (r : VReg) {j : Nat} (hj : j < 16) {s : State} (h : s.gpr .x9 = s.syms kName) :
    exec (.ldrqTbl r .x9 (16 * j) kName kTable) s = some (s.setV r (kQuad j)) := ldK r hj h

/-- SHA256SU0 takes only the first word of its second operand. -/
theorem su0_first {x y y' : BitVec 128} (h : vword y 0 = vword y' 0) : sha256Su0 x y = sha256Su0 x y' := by
  simp only [sha256Su0, h]

/-! ## The parts of a step -/

/-- The registers that the rounds keep. -/
def stay : List VReg :=
  [.v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v24, .v25, .v26, .v27, .v28, .v29, .v30, .v31]

structure Keep (s t : State) : Prop where
  gpr : t.gpr = s.gpr
  sp : t.sp = s.sp
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  syms : t.syms = s.syms
  v : ∀ r ∈ stay, t.v r = s.v r

theorem Keep.iff {s t : State} :
    Keep s t ↔ t.gpr = s.gpr ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.syms = s.syms ∧
      ∀ r ∈ stay, t.v r = s.v r :=
  ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩

theorem Keep.trans {s t u : State} (h : Keep s t) (g : Keep t u) : Keep s u :=
  ⟨g.gpr.trans h.gpr, g.sp.trans h.sp, g.mem.trans h.mem, g.rd.trans h.rd, g.wr.trans h.wr,
    g.syms.trans h.syms, fun r hr => (g.v r hr).trans (h.v r hr)⟩

theorem sym_v (s : State) (r : VReg) (v : BitVec 128) : (s.setV r v).syms = s.syms := rfl

theorem exec_tbl (s : State) (d n m : VReg) : exec (.vop (.tbl d n m)) s = some (s.setV d (look (s.v n) (s.v m))) := rfl
theorem exec_orr (s : State) (d n m : VReg) : exec (.vop (.logic .orr d n m)) s = some (s.setV d (s.v n ||| s.v m)) := rfl
theorem exec_mov (s : State) (d n : VReg) : exec (.vop (.mov d n)) s = some (s.setV d (s.v n)) := rfl

/-- The addresses and constants of the tables. -/
structure Tabs (s : State) : Prop where
  x9 : s.gpr .x9 = s.syms kName
  x13 : s.gpr .x13 = s.syms tabName
  v24 : s.v .v24 = idx₁
  v25 : s.v .v25 = idx₂

theorem Tabs.keep {s t : State} (h : Tabs s) (k : Keep s t) : Tabs t :=
  ⟨by rw [k.gpr, k.syms, h.x9], by rw [k.gpr, k.syms, h.x13], by rw [k.v _ (by decide), h.v24],
    by rw [k.v _ (by decide), h.v25]⟩

variable {P' V' : List Byte}

theorem message_ok {s : State} (h : Tabs s) (h27 : s.v .v27 = tv i j) (hP : P.length = 40) (hV : V.length = 16)
    (hP' : P'.length = 40) (hV' : V'.length = 16) (hi : i < 64) (hj : j < 16) (h0 : s.v .v0 = rv V)
    (h16 : s.v .v16 = rv V') :
    WP isa (.block message) s fun t => Keep s t ∧
      (t.v .v5 = quad (block (msg P i j V)) 1 ∧ t.v .v6 = quad (block (msg P i j V)) 2 ∧
        t.v .v7 = quad (block (msg P i j V)) 3) ∧
      (t.v .v21 = quad (block (msg P' i j V')) 1 ∧ t.v .v22 = quad (block (msg P' i j V')) 2 ∧
        t.v .v23 = quad (block (msg P' i j V')) 3) := by
  rw [← quad₁ hP hV hi hj, ← quad₁ hP' hV' hi hj, ← quad₂ (j := j) (i := i) hP hV, ← quad₂ (j := j) (i := i) hP' hV',
    ← quad₃ (j := j) (i := i) hP hV, ← quad₃ (j := j) (i := i) hP' hV']
  have c3 : conV 3 = delim := by decide
  have c4 : conV 4 = bits := by decide
  apply WP.of_runBlock
  simp -implicitDefEqProofs only [message, runBlock_cons, runStep_some, runBlock_nil, exec_tbl, exec_orr, exec_mov,
    exec_con _ (show 3 < 7 by decide), exec_con _ (show 4 < 7 by decide), RegUpd.v_setV, RegUpd.gpr_setV, sym_v,
    h.x13, h.v24, h.v25, h27, h0, h16, c3, c4, reduceCtorEq, ↓reduceIte, Option.some.injEq, exists_eq_left', eq_self, Keep.iff,
    RegUpd.mem_setV, RegUpd.rd_setV, RegUpd.wr_setV, RegUpd.sp_setV, true_and, and_true]
  intro r hr
  have e : r ≠ .v5 ∧ r ≠ .v6 ∧ r ≠ .v7 ∧ r ≠ .v18 ∧ r ≠ .v21 ∧ r ≠ .v22 ∧ r ≠ .v23 := by revert r; decide
  simp only [e, ite_false]

/-- What the first 96 bytes of `scratch` hold: the states after four rounds, and SHA256SU0 of W₀…W₃. -/
structure Work (H : HashValue) (M N : Block) (s : State) : Prop where
  acc : ∀ q < 6, InRegions (s.rd ++ s.wr) (s.gpr .x19 + BitVec.ofNat 64 (16 * q)) 16
  a : s.mem.read (s.gpr .x19 + BitVec.ofNat 64 0) 16 = abcd (Spec.Sha256.rounds H M 4)
  b : s.mem.read (s.gpr .x19 + BitVec.ofNat 64 16) 16 = efgh (Spec.Sha256.rounds H M 4)
  c : s.mem.read (s.gpr .x19 + BitVec.ofNat 64 32) 16 = abcd (Spec.Sha256.rounds H N 4)
  d : s.mem.read (s.gpr .x19 + BitVec.ofNat 64 48) 16 = efgh (Spec.Sha256.rounds H N 4)
  e : s.mem.read (s.gpr .x19 + BitVec.ofNat 64 64) 16 = sha256Su0 (quad M 0) (quad M 1)
  f : s.mem.read (s.gpr .x19 + BitVec.ofNat 64 80) 16 = sha256Su0 (quad N 0) (quad N 1)

/-- A load of two vectors, as one step. -/
theorem exec_ldpq {t1 t2 : VReg} {n : Reg} {q : Nat} (ht : t1 ≠ t2) (hq : q ≤ 62) {s : State}
    (h : InRegions (s.rd ++ s.wr) (s.gpr n + BitVec.ofNat 64 (16 * q)) 16)
    (h' : InRegions (s.rd ++ s.wr) (s.gpr n + BitVec.ofNat 64 (16 * (q + 1))) 16) :
    exec (.ldpq t1 t2 n (16 * q)) s = some ((s.setV t1 (s.mem.read (s.gpr n + BitVec.ofNat 64 (16 * q)) 16)).setV t2
      (s.mem.read (s.gpr n + BitVec.ofNat 64 (16 * (q + 1))) 16)) := by
  have e : s.gpr n + BitVec.ofNat 64 (16 * (q + 1)) = s.gpr n + BitVec.ofNat 64 (16 * q) + 16 := by
    rw [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
  rw [e] at h' ⊢
  simp only [exec, show 16 * q % 16 = 0 ∧ 16 * q ≤ 1008 by omega, ht, ne_eq, not_false_eq_true, State.load, h, h',
    Option.map_some, Option.bind_some, and_self, ite_true]

/-- The state of the rounds, before the group `n`. -/
abbrev In (H : HashValue) (M N : Block) (n : Nat) (s : State) : Prop :=
  Inputs H M N n (wA n) (wA (n + 1)) (wA (n + 2)) (wA (n + 3)) (wB n) (wB (n + 1)) (wB (n + 2)) (wB (n + 3)) s

theorem step_ok {H : HashValue} {M N : Block} {n : Nat} (hn : n < 16) {s : State} {a b c d e f g h : VReg}
    (q : Inputs H M N n a b c d e f g h s) (h9 : s.gpr .x9 = s.syms kName)
    (safe : ∀ r ∈ [a, b, c, d, e, f, g, h], r ∉ Sha2Pair.scratch)
    (distinct : ∀ r ∈ [b, c, d, f, g, h], r ≠ a ∧ r ≠ e)
    (sep : a ≠ e) (ha : a ∉ stay) (he : e ∉ stay) :
    WP isa (.block (Impl.SlhDsa.AArch64.WotsSha2.four n a e ++ sched a b c d e f g h)) s fun t =>
      Inputs H M N (n + 1) b c d a f g h e t ∧ Keep s t := by
  have free : ∀ r ∈ stay, r ∉ Sha2Pair.scratch := by decide
  have safeA := safe a (by simp)
  have safeE := safe e (by simp)
  simp only [Sha2Pair.scratch, List.mem_cons, List.not_mem_nil, or_false, not_or, forall_eq_or_imp, forall_eq] at safe distinct
  obtain ⟨sb, sc, sd, se, sf, sg, sh, si⟩ := safe
  obtain ⟨db, dc, dd, df, dg, dh⟩ := distinct
  have ea : e ≠ a := Ne.symm sep
  have rev : ∀ r ∈ Sha2Pair.scratch, r ≠ a ∧ r ≠ e := by
    intro r hr
    exact ⟨fun h => safeA (h ▸ hr), fun h => safeE (h ▸ hr)⟩
  simp only [Sha2Pair.scratch, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at rev
  apply WP.of_runBlock
  simp only [Impl.SlhDsa.AArch64.WotsSha2.four, sched, List.cons_append, List.nil_append, reduceCtorEq, ↓reduceIte, and_self,
    runBlock_cons, runStep_some, runBlock_nil, exec_K _ hn h9,
    exec_vop, VOp.eval, RegUpd.v_setV, Option.map_some, Option.some.injEq, exists_eq_left',
    sb, sc, sd, se, sf, sg, sh, si, db, dc, dd, df, dg, dh, sep, ea, rev,
    q.u, q.v, q.x, q.y, q.m0, q.m1, q.m2, q.m3, q.n0, q.n1, q.n2, q.n3, Sha2Pair.four, schedule_eq,
    Sha2Pair.Inputs.iff, Keep.iff, RegUpd.gpr_setV, RegUpd.mem_setV, RegUpd.rd_setV, RegUpd.wr_setV, RegUpd.sp_setV,
    sym_v, true_and]
  intro r hr
  have hr' := free r hr
  simp only [Sha2Pair.scratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
  simp only [hr', show r ≠ a from fun eq => ha (eq ▸ hr), show r ≠ e from fun eq => he (eq ▸ hr), ite_false]


theorem resume_ok {H : HashValue} {M N : Block} {s : State} (w : Work H M N s)
    (m : s.v .v5 = quad M 1 ∧ s.v .v6 = quad M 2 ∧ s.v .v7 = quad M 3)
    (n : s.v .v21 = quad N 1 ∧ s.v .v22 = quad N 2 ∧ s.v .v23 = quad N 3) :
    WP isa (.block resume) s fun t => In H M N 1 t ∧ Keep s t := by
  apply WP.of_runBlock
  have l₀ := fun t => exec_ldpq (t1 := .v0) (t2 := .v1) (n := .x19) (q := 0) (s := t) (by decide) (by decide)
  have l₁ := fun t => exec_ldpq (t1 := .v16) (t2 := .v17) (n := .x19) (q := 2) (s := t) (by decide) (by decide)
  have l₂ := fun t => exec_ldpq (t1 := .v4) (t2 := .v20) (n := .x19) (q := 4) (s := t) (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd] at l₀ l₁ l₂
  have a := w.acc
  have a0 := a 0 (by decide); have a1 := a 1 (by decide); have a2 := a 2 (by decide)
  have a3 := a 3 (by decide); have a4 := a 4 (by decide); have a5 := a 5 (by decide)
  simp only [Nat.reduceMul] at a0 a1 a2 a3 a4 a5
  simp -implicitDefEqProofs only [resume, runBlock_cons, runStep_some, runBlock_nil, l₀, l₁, l₂, a0, a1, a2, a3, a4, a5,
    w.a, w.b, w.c, w.d, w.e, w.f, m, n, exec_vop, VOp.eval, RegUpd.v_setV, Option.map_some, reduceCtorEq, ↓reduceIte,
    Option.some.injEq, exists_eq_left', RegUpd.gpr_setV, RegUpd.mem_setV, RegUpd.rd_setV, RegUpd.wr_setV, RegUpd.sp_setV,
    sym_v, Keep.iff, In, Sha2Pair.Inputs.iff, wA, wB, Nat.reduceAdd, Nat.reduceMod, List.getD_cons_succ, List.getD_cons_zero,
    schedule_eq, true_and, and_true]
  intro r hr
  have e : r ≠ .v0 ∧ r ≠ .v1 ∧ r ≠ .v16 ∧ r ≠ .v17 ∧ r ≠ .v4 ∧ r ≠ .v20 := by revert r; decide
  simp only [e, ite_false]

theorem w_mod (i : Nat) : wA i = wA (i % 4) ∧ wB i = wB (i % 4) := by simp only [wA, wB, Nat.mod_mod, and_self]

/-- Group `n + 1` of the rounds. -/
theorem middle_ok {H : HashValue} {M N : Block} {n : Nat} (hn : n < 16) {s : State} (q : In H M N n s)
    (h9 : s.gpr .x9 = s.syms kName) :
    WP isa (.block (middle n)) s fun t => In H M N (n + 1) t ∧ Keep s t := by
  have side : ∀ c < 4,
      (∀ r ∈ [wA c, wA (c + 1), wA (c + 2), wA (c + 3), wB c, wB (c + 1), wB (c + 2), wB (c + 3)], r ∉ Sha2Pair.scratch) ∧
      (∀ r ∈ [wA (c + 1), wA (c + 2), wA (c + 3), wB (c + 1), wB (c + 2), wB (c + 3)], r ≠ wA c ∧ r ≠ wB c) ∧
      wA c ≠ wB c ∧ wA c ∉ stay ∧ wB c ∉ stay := by decide
  have e : ∀ k, wA (n + k) = wA (n % 4 + k) ∧ wB (n + k) = wB (n % 4 + k) := fun k => by
    rw [(w_mod (n + k)).1, (w_mod (n + k)).2, (w_mod (n % 4 + k)).1, (w_mod (n % 4 + k)).2, Nat.mod_add_mod]
    exact ⟨rfl, rfl⟩
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4
  simp only [Nat.add_zero] at e0
  have z : wA (n % 4 + 4) = wA (n % 4) ∧ wB (n % 4 + 4) = wB (n % 4) := by
    simp only [wA, wB, Nat.add_mod_right, and_self]
  obtain ⟨s₁, s₂, s₃, s₄, s₅⟩ := side (n % 4) (Nat.mod_lt _ (by decide))
  unfold middle
  simp only [In, Nat.add_assoc, Nat.reduceAdd, e0, e1, e2, e3, e4, z] at q ⊢
  exact step_ok hn q h9 s₁ s₂ s₃ s₄ s₅

/-- The groups 2 to 12 of the rounds. -/
theorem middles_ok {H : HashValue} {M N : Block} {s : State} (q : In H M N 1 s) (h : Tabs s) :
    WP isa (.block ((List.range 11).flatMap (fun i => middle (i + 1)))) s fun t => In H M N 12 t ∧ Keep s t := by
  refine Blocks.wp_range_flatMap 11 (P := fun n t => In H M N (n + 1) t ∧ Keep s t)
    ⟨q, ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩ fun n hn t ⟨q, k⟩ => ?_
  exact WP.mono (middle_ok (by omega) q (h.keep k).x9) fun u ⟨q', k'⟩ => ⟨q', k.trans k'⟩

theorem final_ok {H : HashValue} {M N : Block} {s : State} (q : In H M N 12 s) (h9 : s.gpr .x9 = s.syms kName) :
    WP isa (.block final) s fun t => Sha2Pair.Truncated H M N t ∧ Keep s t := by
  have f := Sha2Pair.four H M; have g := Sha2Pair.four H N
  apply WP.of_runBlock
  simp only [In, wA, wB, Nat.reduceMod, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero] at q
  simp -implicitDefEqProofs only [final, Impl.SlhDsa.AArch64.WotsSha2.four, List.cons_append, List.nil_append, reduceCtorEq, ↓reduceIte, and_self,
    runBlock_cons, runStep_some, runBlock_nil, exec_K _ (show 12 < 16 by decide), exec_K _ (show 13 < 16 by decide),
    exec_K _ (show 14 < 16 by decide), exec_K _ (show 15 < 16 by decide), h9, eq_self,
    exec_vop, VOp.eval, RegUpd.v_setV, Option.map_some, Option.some.injEq, exists_eq_left',
    q.u, q.v, q.x, q.y, q.m0, q.m1, q.m2, q.m3, q.n0, q.n1, q.n2, q.n3, f, g,
    Sha2Pair.Truncated, Keep.iff, RegUpd.gpr_setV, RegUpd.mem_setV, RegUpd.rd_setV, RegUpd.wr_setV, RegUpd.sp_setV,
    sym_v, true_and]
  intro r hr
  have e : r ∉ Sha2Pair.scratch := by revert r; decide
  simp only [Sha2Pair.scratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at e
  simp only [e, ite_false]


/-! ## The captures, and the next step's inputs -/

/-- The vector of four `w`. -/
def dup (w : BitVec 32) : BitVec 128 := ofVWords w w w w

theorem cmeq_dup (a b : BitVec 32) :
    VArr.s4.map2 (fun w x y => if x = y then BitVec.allOnes w else 0) (dup a) (dup b) =
      if a = b then BitVec.allOnes 128 else 0 := by
  simp only [VArr.map2, dup, vword_ofVWords_0, vword_ofVWords_1, vword_ofVWords_2, vword_ofVWords_3]
  by_cases h : a = b
  · simp only [h, ite_true]; decide
  · simp only [h, ite_false]; decide

theorem bit_mask (d n : BitVec 128) (p : Prop) [Decidable p] :
    VSelOp.bit.eval d n (if p then BitVec.allOnes 128 else 0) = if p then n else d := by
  by_cases h : p
  · simp only [h, ite_true, VSelOp.eval, BitVec.and_allOnes, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · simp only [h, ite_false, VSelOp.eval, show ∀ x : BitVec 128, x &&& 0 = 0 from fun _ => BitVec.and_zero, show ∀ x : BitVec 128, x ^^^ 0 = x from fun _ => BitVec.xor_zero]

/-- What a capture leaves, and the start of a step does not read. -/
structure Side (rs : List VReg) (s t : State) : Prop where
  gpr : t.gpr = s.gpr
  sp : t.sp = s.sp
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  syms : t.syms = s.syms
  v : ∀ r, r ∉ rs → t.v r = s.v r

theorem Side.iff {rs : List VReg} {s t : State} :
    Side rs s t ↔ t.gpr = s.gpr ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.syms = s.syms ∧
      ∀ r, r ∉ rs → t.v r = s.v r :=
  ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩

theorem capture_ok {s : State} {w w' c : BitVec 32} (h29 : s.v .v29 = dup w) (h30 : s.v .v30 = dup w')
    (h31 : s.v .v31 = dup c) :
    WP isa (.block capture) s fun t => Side [.v2, .v3, .v26] s t ∧
      t.v .v26 = if w' = c then s.v .v16 else if w = c then s.v .v0 else s.v .v26 := by
  apply WP.of_runBlock
  simp only [capture, runBlock_cons, runStep_some, runBlock_nil, exec_vop, VOp.eval, RegUpd.v_setV, Option.map_some,
    reduceCtorEq, ↓reduceIte, Option.some.injEq, exists_eq_left', Side.iff, RegUpd.gpr_setV, RegUpd.mem_setV,
    RegUpd.rd_setV, RegUpd.wr_setV, RegUpd.sp_setV, sym_v, true_and, h29, h30, h31, cmeq_dup, bit_mask, and_true]
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [hr, ite_false]

theorem tv_next : ∀ i < 64, ∀ j < 15, VArr.s4.map2 (fun _ x y => x + y) (tv i j) (conV 5) = tv i (j + 1) := by
  decide +kernel

theorem dup_next : ∀ j < 15, VArr.s4.map2 (fun _ x y => x + y) (dup (BitVec.ofNat 32 j)) (conV 6) =
    dup (BitVec.ofNat 32 (j + 1)) := by decide +kernel

/-- `F`'s first 16 bytes, in the register. -/
theorem rv_thV (H : HashValue) {X : List Byte} (hx : X.length = 64) :
    rv (Thash4Sha2.thV H X) = abcd (Spec.Sha256.compress H (block X)) := by
  have e : Thash4Sha2.thV H X = (List.range 16).map (vbyte (VRevOp.rev32b.eval (abcd (Spec.Sha256.compress H (block X))))) := by
    rw [Sha2Pair.digest, Thash4Sha2.thV, show nbOf X.length = 1 by rw [hx]; rfl]
    exact congrArg (fun x => (Proof.Sha256.md.digest x).take 16) (Proof.Sha256.md.compressList_one H (tail X))
  refine Tbl.vbyte_ext fun j hj => ?_
  have := flip_lt hj
  rw [vbyte_rv _ hj, e, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range this, Option.map_some,
    Option.getD_some, vbyte_rev _ this, flip_flip j hj]

/-- The end of a step. -/
theorem advance_ok {H : HashValue} {M N : Block} {s : State} (h : Sha2Pair.Truncated H M N s) (t : Tabs s)
    (h28 : s.v .v28 = abcd H) (h27 : s.v .v27 = tv i j) (h31 : s.v .v31 = dup (BitVec.ofNat 32 j)) (hi : i < 64) (hj : j < 15) :
    WP isa (.block advance) s fun t => Side [.v0, .v16, .v2, .v3, .v27, .v31] s t ∧
      t.v .v0 = abcd (Spec.Sha256.compress H M) ∧ t.v .v16 = abcd (Spec.Sha256.compress H N) ∧
      t.v .v27 = tv i (j + 1) ∧ t.v .v31 = dup (BitVec.ofNat 32 (j + 1)) := by
  have a := tv_next i hi j hj; have b := dup_next j hj
  apply WP.of_runBlock
  simp -implicitDefEqProofs only [advance, runBlock_cons, runStep_some, runBlock_nil, exec_vop, VOp.eval, RegUpd.v_setV, Option.map_some,
    exec_con _ (show 5 < 7 by decide), exec_con _ (show 6 < 7 by decide), t.x13, eq_self,
    reduceCtorEq, ↓reduceIte, Option.some.injEq, exists_eq_left', Side.iff, RegUpd.gpr_setV, RegUpd.mem_setV,
    RegUpd.rd_setV, RegUpd.wr_setV, RegUpd.sp_setV, sym_v, true_and, h.1, h.2, h28, h27, h31, a, b, add_abcd,
    show ∀ M, Spec.Sha256.compress H M = Vector.zipWith (· + ·) (Spec.Sha256.rounds H M 64) H from fun _ => rfl, and_true]
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [hr, ite_false]


/-! ## A step -/

theorem vword_zero {x y : BitVec 128} (h : ∀ b < 4, vbyte x b = vbyte y b) : vword x 0 = vword y 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have := congrArg (fun z => z.getLsbD (k % 8)) (h (k / 8) (by omega))
  simpa only [vword, vbyte, BitVec.getLsbD_extractLsb', hk, Nat.mod_lt k (show 0 < 8 by decide), decide_true, Bool.true_and,
    Nat.mul_zero, Nat.zero_add, Nat.div_add_mod] using this

theorem rounds_first (H : HashValue) (M : Block) :
    abcd (Spec.Sha256.rounds H M 4) =
        sha256Hash (abcd H) (efgh H) (VArr.s4.map2 (fun _ x y => x + y) (kQuad 0) (quad M 0)) true ∧
      efgh (Spec.Sha256.rounds H M 4) =
        sha256Hash (abcd H) (efgh H) (VArr.s4.map2 (fun _ x y => x + y) (kQuad 0) (quad M 0)) false :=
  ⟨(Sha2Pair.four H M 0 true).symm, (Sha2Pair.four H M 0 false).symm⟩

/-- The state after four rounds, and SHA256SU0 of the first words, are the same in every step. -/
theorem shared_eq (H : HashValue) (hP : P.length = 40) (hV : V.length = 16) {U : List Byte} (hU : U.length = 16)
    (hi : i < 64) (hj : j < 16) :
    (abcd (Spec.Sha256.rounds H (block (msg P i j V)) 4) = abcd (Spec.Sha256.rounds H (block (msg P i 0 U)) 4) ∧
      efgh (Spec.Sha256.rounds H (block (msg P i j V)) 4) = efgh (Spec.Sha256.rounds H (block (msg P i 0 U)) 4)) ∧
      sha256Su0 (quad (block (msg P i j V)) 0) (quad (block (msg P i j V)) 1) =
        sha256Su0 (quad (block (msg P i 0 U)) 0) (quad (block (msg P i 0 U)) 1) := by
  have e := quad₀ (i := i) (j := j) hP hV hU 0
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [(rounds_first _ _).1, (rounds_first _ _).1, e]
  · rw [(rounds_first _ _).2, (rounds_first _ _).2, e]
  · rw [e, ← quad₁ hP hV hi hj, ← quad₁ hP hU hi (by decide)]
    refine su0_first (vword_zero fun b hb => ?_)
    rw [Tbl.vbyte_or, Tbl.vbyte_or, look_byte _ _ (by omega), look_byte _ _ (by omega), idx₁_byte b (by omega),
      ite_eq_left (show b < 4 ∨ 6 ≤ b ∧ b < 8 from .inl hb), tv_byte i hi j hj b (by omega),
      tv_byte i hi 0 (by decide) b (by omega), ite_eq_right (show ¬ b = 6 by omega), ite_eq_right (show ¬ b = 6 by omega),
      ite_eq_right (show ¬ 255 < 16 by decide), ite_eq_right (show ¬ 255 < 16 by decide)]

theorem Work.next {H : HashValue} {s : State} {U U' : List Byte} (w : Work H (block (msg P i 0 U)) (block (msg P' i 0 U')) s)
    (hP : P.length = 40) (hP' : P'.length = 40) (hV : V.length = 16) (hV' : V'.length = 16) (hU : U.length = 16)
    (hU' : U'.length = 16) (hi : i < 64) (hj : j < 16) : Work H (block (msg P i j V)) (block (msg P' i j V')) s := by
  obtain ⟨⟨a, b⟩, e⟩ := shared_eq (V := V) (j := j) H hP hV hU hi hj
  obtain ⟨⟨c, d⟩, f⟩ := shared_eq (V := V') (j := j) H hP' hV' hU' hi hj
  exact ⟨w.acc, by rw [a, w.a], by rw [b, w.b], by rw [c, w.c], by rw [d, w.d], by rw [e, w.e], by rw [f, w.f]⟩

theorem Work.keep {H : HashValue} {M N : Block} {s t : State} (w : Work H M N s) (g : t.gpr = s.gpr) (m : t.mem = s.mem)
    (rd : t.rd = s.rd) (wr : t.wr = s.wr) : Work H M N t := by
  exact ⟨by rw [rd, wr, g]; exact w.acc, by rw [m, g]; exact w.a, by rw [m, g]; exact w.b, by rw [m, g]; exact w.c,
    by rw [m, g]; exact w.d, by rw [m, g]; exact w.e, by rw [m, g]; exact w.f⟩

/-- The signature element before step `j`: the value of the lane whose target it reached, or `E`. -/
def sel (w w' : BitVec 32) (f f' : Nat → List Byte) (E : BitVec 128) : Nat → BitVec 128
  | 0 => E
  | j + 1 => if w' = BitVec.ofNat 32 j then rv (f' j) else if w = BitVec.ofNat 32 j then rv (f j) else sel w w' f f' E j

/-- Two chains of values, from the prefixes `P` and `P'` of their messages. -/
structure Chains (H : HashValue) (P P' : List Byte) (i : Nat) (f f' : Nat → List Byte) : Prop where
  hP : P.length = 40
  hP' : P'.length = 40
  hi : i < 64
  len : ∀ j, (f j).length = 16
  len' : ∀ j, (f' j).length = 16
  next : ∀ j < 15, f (j + 1) = Thash4Sha2.thV H (msg P i j (f j))
  next' : ∀ j < 15, f' (j + 1) = Thash4Sha2.thV H (msg P' i j (f' j))

/-- Before step `j`. -/
structure Run (H : HashValue) (P P' : List Byte) (i : Nat) (f f' : Nat → List Byte) (w w' : BitVec 32) (E : BitVec 128)
    (j : Nat) (s : State) : Prop where
  tabs : Tabs s
  work : Work H (block (msg P i 0 (f 0))) (block (msg P' i 0 (f' 0))) s
  v0 : s.v .v0 = rv (f j)
  v16 : s.v .v16 = rv (f' j)
  v26 : s.v .v26 = sel w w' f f' E j
  v27 : s.v .v27 = tv i j
  v28 : s.v .v28 = abcd H
  v29 : s.v .v29 = dup w
  v30 : s.v .v30 = dup w'
  v31 : s.v .v31 = dup (BitVec.ofNat 32 j)

/-- What the steps keep: all but vector registers, and `v8` to `v15`. -/
abbrev Same := Side [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25,
  .v26, .v27, .v28, .v29, .v30, .v31]

private theorem order_ok : Schedule.ok .x30 order plain = true := by lit_decide

theorem plain_ok {H : HashValue} {f f' : Nat → List Byte} {w w' : BitVec 32} {E : BitVec 128} (c : Chains H P P' i f f')
    {s : State} (hj : j < 15) (r : Run H P P' i f f' w w' E j s) :
    WP isa (.block plain) s fun t => Run H P P' i f f' w w' E (j + 1) t ∧ Same s t := by
  have hj' : j < 16 := by omega
  refine WP.block_append (WP.mono (capture_ok r.v29 r.v30 r.v31) fun a ⟨ka, ca⟩ => ?_)
  have va := fun g (h : g ∉ [VReg.v2, .v3, .v26]) => ka.v g h
  have ta : Tabs a := ⟨by rw [ka.gpr, ka.syms, r.tabs.x9], by rw [ka.gpr, ka.syms, r.tabs.x13],
    by rw [va _ (by decide), r.tabs.v24], by rw [va _ (by decide), r.tabs.v25]⟩
  refine WP.block_append (WP.mono (message_ok ta (by rw [va _ (by decide), r.v27]) c.hP (c.len j) c.hP' (c.len' j) c.hi hj'
    (by rw [va _ (by decide), r.v0]) (by rw [va _ (by decide), r.v16])) fun b ⟨kb, mb, nb⟩ => ?_)
  have wb := ((r.work.keep ka.gpr ka.mem ka.rd ka.wr).keep kb.gpr kb.mem kb.rd kb.wr).next c.hP c.hP' (c.len j) (c.len' j)
    (c.len 0) (c.len' 0) c.hi hj'
  refine WP.block_append (WP.mono (resume_ok wb mb nb) fun d ⟨qd, kd⟩ => ?_)
  have kd' := kb.trans kd
  refine WP.block_append (WP.mono (middles_ok qd (ta.keep kd')) fun e ⟨qe, ke⟩ => ?_)
  have ke' := kd'.trans ke
  refine WP.block_append (WP.mono (final_ok qe (ta.keep ke').x9) fun g ⟨qg, kg⟩ => ?_)
  have kg' := ke'.trans kg
  have tg := ta.keep kg'
  have vg : ∀ x ∈ stay, x ∉ [VReg.v2, .v3, .v26] → g.v x = s.v x := fun x h h' => (kg'.v x h).trans (va x h')
  refine WP.mono (advance_ok qg tg (by rw [vg _ (by decide) (by decide), r.v28]) (by rw [vg _ (by decide) (by decide), r.v27])
    (by rw [vg _ (by decide) (by decide), r.v31]) c.hi hj) fun t ⟨kt, x0, x16, x27, x31⟩ => ?_
  have vt : ∀ x ∈ stay, x ∉ [VReg.v2, .v3, .v26, .v0, .v16, .v2, .v3, .v27, .v31] → t.v x = s.v x := fun x h h' => by
    rw [kt.v x (fun m => h' (List.mem_append_right [VReg.v2, .v3, .v26] m)),
      vg x h (fun m => h' (List.mem_append_left [VReg.v0, .v16, .v2, .v3, .v27, .v31] m))]
  have gp : t.gpr = s.gpr := by rw [kt.gpr, kg'.gpr, ka.gpr]
  have me : t.mem = s.mem := by rw [kt.mem, kg'.mem, ka.mem]
  have rd : t.rd = s.rd := by rw [kt.rd, kg'.rd, ka.rd]
  have wr : t.wr = s.wr := by rw [kt.wr, kg'.wr, ka.wr]
  have sy : t.syms = s.syms := by rw [kt.syms, kg'.syms, ka.syms]
  refine ⟨⟨⟨by rw [gp, sy, r.tabs.x9], by rw [gp, sy, r.tabs.x13], by rw [vt _ (by decide) (by decide), r.tabs.v24],
      by rw [vt _ (by decide) (by decide), r.tabs.v25]⟩, r.work.keep gp me rd wr, ?_, ?_, ?_, x27,
      by rw [vt _ (by decide) (by decide), r.v28], by rw [vt _ (by decide) (by decide), r.v29],
      by rw [vt _ (by decide) (by decide), r.v30], x31⟩,
    gp, by rw [kt.sp, kg'.sp, ka.sp], me, rd, wr, sy, fun x hx => vt x ?_ ?_⟩
  · rw [x0, c.next j hj, rv_thV H (msg_len c.hP (c.len j))]
  · rw [x16, c.next' j hj, rv_thV H (msg_len c.hP' (c.len' j))]
  · rw [kt.v _ (by decide), kg'.v _ (by decide), ca, r.v16, r.v0, r.v26, sel]
  · revert hx; cases x <;> decide
  · revert hx; cases x <;> decide

theorem body_ok {H : HashValue} {f f' : Nat → List Byte} {w w' : BitVec 32} {E : BitVec 128} (c : Chains H P P' i f f')
    {s : State} (hj : j < 15) (r : Run H P P' i f f' w w' E j s) {is : List Instr} {Q : State → Prop}
    (k : ∀ t, Run H P P' i f f' w w' E (j + 1) t → Same s t → WP isa (.block is) t Q) :
    WP isa (.block (body ++ is)) s Q :=
  Schedule.WP.schedule order_ok (WP.block_append (WP.mono (plain_ok c hj r) fun t ⟨r', h⟩ => k t r' h))

end VG.Proof.SlhDsa.AArch64.WotsSha2
