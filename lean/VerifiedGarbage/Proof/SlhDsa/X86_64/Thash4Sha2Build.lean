module

public import VerifiedGarbage.Proof.SlhDsa.Thash4Sha2Spec
public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Contract
public import VerifiedGarbage.Impl.SlhDsa.X86_64.Thash4Sha2
public import VerifiedGarbage.Proof.Framework.X86_64.Steps
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Sha3.X86_64.Permute

/-!
# SLH-DSA on x86-64: SHA2's `thash4`, building a lane's blocks

The instructions of `Thash4Sha2.thash4` one at a time, and what `build`
leaves in `work` for a lane: the hash value after the key's block in
`work[st]` and the blocks of `tail X` (its bytes `tb X`) in `work[buf]`
(`build_ok`). The bytes the code has stored so far at `B` are those of a
function `f` (`Cont`): each store continues them (`cont_write`), whatever
the bytes after them, which a later store overwrites.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Thash4Sha2

open VG VG.X86_64 VG.X86_64.Steps
open VG.Impl.SlhDsa.X86_64.Thash4Sha2
open VG.Proof.SlhDsa.Thash4Sha2
open VG.Impl.Sha3.X86_64 (at_)

/-! ## Bytes in memory -/

/-- The `k` bytes at `B` are `f`'s. -/
def Cont (m : Mem) (B : Addr) (f : Nat → Byte) (k : Nat) : Prop :=
  ∀ j < k, m (B + BitVec.ofNat 64 j) = f j

theorem cont_zero (m : Mem) (B : Addr) (f : Nat → Byte) : Cont m B f 0 := fun _ h => absurd h (Nat.not_lt_zero _)

theorem cont_mono {m : Mem} {B : Addr} {f : Nat → Byte} {k k' : Nat} (h : Cont m B f k) (hk : k' ≤ k) :
    Cont m B f k' := fun j hj => h j (by omega)

/-- A store of `w` bytes at offset `o`, of which those before `k` are `f`'s,
after `f`'s first `o` bytes. -/
theorem cont_write {m : Mem} {B : Addr} {f : Nat → Byte} {o k w : Nat} {v : BitVec (8 * w)}
    (hc : Cont m B f o) (hok : o ≤ k) (hk : k ≤ o + w) (hfit : o + w < 2 ^ 64)
    (hv : ∀ i < w, o + i < k → v.extractLsb' (8 * i) 8 = f (o + i)) :
    Cont (m.write (B + BitVec.ofNat 64 o) w v) B f k := by
  intro j hj
  simp only [Mem.write]
  rw [Offset.sub_toNat' B (d := o) (e := j) (by omega) (by omega)]
  by_cases h : o ≤ j
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    have := hv (j - o) (by omega) (by omega)
    rwa [show o + (j - o) = j by omega] at this
  · rw [ite_eq_right h, ite_eq_right (by omega)]
    exact hc j (by omega)

/-- `Cont` through a store elsewhere. -/
theorem cont_write_sep {m : Mem} {B a : Addr} {f : Nat → Byte} {k w : Nat} {v : BitVec (8 * w)}
    (hc : Cont m B f k) (hs : Mem.Sep a w B k) (hk : k ≤ 2 ^ 64) : Cont (m.write a w v) B f k := by
  intro j hj
  rw [Mem.write_apply fun h => hs _ h (by rw [Mem.sub_ofNat_toNat B (by omega_using [hj, hk])]; exact hj)]
  exact hc j hj

theorem cont_writeW64 {m : Mem} {B : Addr} {f : Nat → Byte} {o k : Nat} {v : BitVec 64}
    (hc : Cont m B f o) (hok : o ≤ k) (hk : k ≤ o + 8) (hfit : o + 8 < 2 ^ 64)
    (hv : ∀ i < 8, o + i < k → v.extractLsb' (8 * i) 8 = f (o + i)) :
    Cont (m.writeW (B + BitVec.ofNat 64 o) v) B f k :=
  cont_write (w := 8) (v := v.setWidth (8 * (64 / 8))) hc hok hk hfit fun i hi hik => by
    rw [← hv i hi hik]; rfl

theorem cont_writeW32 {m : Mem} {B : Addr} {f : Nat → Byte} {o k : Nat} {v : BitVec 32}
    (hc : Cont m B f o) (hok : o ≤ k) (hk : k ≤ o + 4) (hfit : o + 4 < 2 ^ 64)
    (hv : ∀ i < 4, o + i < k → v.extractLsb' (8 * i) 8 = f (o + i)) :
    Cont (m.writeW (B + BitVec.ofNat 64 o) v) B f k :=
  cont_write (w := 4) (v := v.setWidth (8 * (32 / 8))) hc hok hk hfit fun i hi hik => by
    rw [← hv i hi hik]; rfl

theorem cont_writeW128 {m : Mem} {B : Addr} {f : Nat → Byte} {o : Nat} {v : BitVec 128}
    (hc : Cont m B f o) (hfit : o + 16 < 2 ^ 64) (hv : ∀ i < 16, byte v i = f (o + i)) :
    Cont (m.writeW (B + BitVec.ofNat 64 o) v) B f (o + 16) :=
  cont_write (w := 16) (v := v.setWidth (8 * (128 / 8))) hc (by omega) (by omega) hfit fun i hi _ => by
    rw [← hv i hi]; rfl

theorem cont_writeW_sep {m : Mem} {B a : Addr} {f : Nat → Byte} {k w : Nat} {v : BitVec w}
    (hc : Cont m B f k) (hs : Mem.Sep a (w / 8) B k) (hk : k ≤ 2 ^ 64) : Cont (m.writeW a v) B f k :=
  cont_write_sep hc hs hk

/-- Byte `i` of a quadword read. -/
theorem byte_readW64 (m : Mem) (a : Addr) {i : Nat} (hi : i < 8) :
    (m.readW a 64).extractLsb' (8 * i) 8 = m (a + BitVec.ofNat 64 i) := by
  rw [← Mem.extractLsb'_read m a (n := 8) hi]
  simp only [Mem.readW]
  rfl

/-- Byte `i` of a load of 16 bytes. -/
theorem byte_readW128 (m : Mem) (a : Addr) {i : Nat} (hi : i < 16) :
    byte (m.readW a 128) i = m (a + BitVec.ofNat 64 i) := by
  rw [byte, ← Mem.extractLsb'_read m a (n := 16) hi]
  simp only [Mem.readW]
  rfl

/-! ## Bytes of SSE registers -/

theorem byte_or (a b : BitVec 128) (i : Nat) : byte (a ||| b) i = byte a i ||| byte b i := by
  simp only [byte, BitVec.extractLsb'_or]

theorem zero_or (x : Byte) : 0 ||| x = x := BitVec.zero_or
theorem or_zero (x : Byte) : x ||| 0 = x := BitVec.or_zero

theorem byte_zero (i : Nat) : byte 0 i = 0 := by
  simp only [byte]; exact BitVec.extractLsb'_zero

/-- Byte `i` of a quadword moved to an SSE register. -/
theorem byte_movq (v : BitVec 64) {i : Nat} (hi : i < 16) :
    byte ((0 : BitVec 64) ++ v) i = if i < 8 then v.extractLsb' (8 * i) 8 else 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [byte, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, BitVec.getLsbD_append]
  by_cases c : i < 8
  · rw [ite_eq_left (show 8 * i + j < 64 by omega), ite_eq_left c, BitVec.getLsbD_extractLsb', decide_eq_true hj,
      Bool.true_and]
  · rw [ite_eq_right (show ¬ 8 * i + j < 64 by omega), ite_eq_right c]; simp

theorem byte_shl (x : BitVec 128) {n i : Nat} (hi : i < 16) :
    byte (x <<< (8 * n)) i = if i < n then 0 else byte x (i - n) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [byte, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, BitVec.getLsbD_shiftLeft,
    decide_eq_true (show 8 * i + j < 128 by omega)]
  by_cases c : i < n
  · rw [ite_eq_left c, decide_eq_true (show 8 * i + j < 8 * n by omega), Bool.not_true, Bool.false_and]
    exact BitVec.getLsbD_zero.symm
  · rw [ite_eq_right c, decide_eq_false (show ¬ 8 * i + j < 8 * n by omega), Bool.not_false, Bool.true_and,
      BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and]
    exact congrArg _ (by omega)

theorem byte_shr (x : BitVec 128) {n i : Nat} : byte (x >>> (8 * n)) i = byte x (n + i) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [byte, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight]
  exact congrArg _ (by omega)

/-- Bytes 0 to 5 of a quadword shifted right by two are its bytes 2 to 7, and the others zero. -/
theorem byte64_shr16 (x : BitVec 64) {i : Nat} :
    (x >>> 16).extractLsb' (8 * i) 8 = if i < 6 then x.extractLsb' (8 * (i + 2)) 8 else 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight]
  by_cases c : i < 6
  · rw [ite_eq_left c, BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and]
    exact congrArg _ (by omega)
  · rw [ite_eq_right c, BitVec.getLsbD_of_ge _ _ (by omega)]; exact BitVec.getLsbD_zero.symm

/-! ## Instructions -/

theorem Upd.withFlags (s : State) (cf o zf sf : Option Bool) (d : Reg) (v : BitVec 64) :
    Upd s ((s.setFlags cf o zf sf).setReg d v) d v :=
  ⟨by simp [State.setReg], fun r h => by simp [State.setReg, State.setFlags, h], rfl, rfl, rfl, rfl⟩

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem wp_mov32m {d : Reg} {m : MemOp} {a : Addr} (ha : s.ea m = a) (hin : InRegions (s.rd ++ s.wr) a 4)
    (k : ∀ s', Upd s s' d ((s.mem.readW a 32).setWidth 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.mov32 d (.mem m) :: is)) s Q := by
  refine WP.cons (s' := s.setReg d ((s.mem.readW a 32).setWidth 64)) ?_ (k _ (Upd.setReg _ _ _))
  simp [reduceExec, readSrc32, State.load32, State.setReg32, ha, hin]

theorem wp_store32 {m : MemOp} {r : Reg} {a : Addr} (ha : s.ea m = a) (hout : InRegions s.wr a 4)
    (k : ∀ s', Mupd s s' (s.mem.writeW a ((s.gpr r).setWidth 32)) → WP isa (.block is) s' Q) :
    WP isa (.block (.store32 m r :: is)) s Q := by
  refine WP.cons (s' := { s with mem := s.mem.writeW a ((s.gpr r).setWidth 32) }) ?_ (k _ ⟨rfl, rfl, rfl, rfl, rfl⟩)
  simp [reduceExec, State.store32, ha, hout]

theorem wp_bswap32 {d : Reg}
    (k : ∀ s', Upd s s' d ((bswap32 ((s.gpr d).setWidth 32)).setWidth 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.bswap32 d :: is)) s Q :=
  WP.cons rfl (k _ (Upd.setReg _ _ _))

theorem wp_shl {d : Reg} {n : Nat} (h₁ : 1 ≤ n) (h₂ : n ≤ 63)
    (k : ∀ s', Upd s s' d (s.gpr d <<< n) → WP isa (.block is) s' Q) :
    WP isa (.block (.shift .shl d n :: is)) s Q := by
  have e : exec (.shift .shl d n) s = some ((s.setFlags (some ((s.gpr d).getLsbD (64 - n)))
      (if n = 1 then some ((s.gpr d <<< n).msb ^^ (s.gpr d).getLsbD (64 - n)) else none)
      (some (s.gpr d <<< n == 0)) (some (s.gpr d <<< n).msb)).setReg d (s.gpr d <<< n)) := by
    simp only [reduceExec, execShift, h₁, h₂, and_self, ite_true]
  exact WP.cons e (k _ (Upd.withFlags _ _ _ _ _ _ _))

theorem wp_shr {d : Reg} {n : Nat} (h₁ : 1 ≤ n) (h₂ : n ≤ 63)
    (k : ∀ s', Upd s s' d (s.gpr d >>> n) → WP isa (.block is) s' Q) :
    WP isa (.block (.shift .shr d n :: is)) s Q := by
  have e : exec (.shift .shr d n) s = some ((s.setFlags (some ((s.gpr d).getLsbD (n - 1)))
      (if n = 1 then some (s.gpr d).msb else none) (some (s.gpr d >>> n == 0))
      (some (s.gpr d >>> n).msb)).setReg d (s.gpr d >>> n)) := by
    simp only [reduceExec, execShift, h₁, h₂, and_self, ite_true]
  exact WP.cons e (k _ (Upd.withFlags _ _ _ _ _ _ _))

theorem wp_or {d r : Reg} (k : ∀ s', Upd s s' d (s.gpr d ||| s.gpr r) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .or d (.reg r) :: is)) s Q :=
  WP.cons rfl (k _ (Upd.flags _ _ _ _ _ _))

theorem wp_subi {d : Reg} {v : BitVec 32}
    (k : ∀ s', Upd s s' d (s.gpr d - v.signExtend 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .sub d (.imm v) :: is)) s Q :=
  WP.cons rfl (k _ (Upd.flags _ _ _ _ _ _))

/-- `s'` is `s` with SSE register `d` set to `v`. -/
structure Xupd (s s' : State) (d : XReg) (v : BitVec 128) : Prop where
  xmm : s'.xmm d = v
  other : ∀ r, r ≠ d → s'.xmm r = s.xmm r
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  zf : s'.zf = s.zf

theorem Xupd.setXmm (s : State) (d : XReg) (v : BitVec 128) : Xupd s (s.setXmm d v) d v :=
  ⟨RegUpd.xmm_setXmm_self .., fun _ h => RegUpd.xmm_setXmm_of_ne _ _ h, rfl, rfl, rfl, rfl, rfl⟩

theorem wp_xload {d : XReg} {m : MemOp} {a : Addr} (ha : s.ea m = a) (hin : InRegions (s.rd ++ s.wr) a 16)
    (k : ∀ s', Xupd s s' d (s.mem.readW a 128) → WP isa (.block is) s' Q) :
    WP isa (.block (.movdquLoad d m :: is)) s Q := by
  refine WP.cons (s' := s.setXmm d (s.mem.readW a 128)) ?_ (k _ (Xupd.setXmm _ _ _))
  simp [reduceExec, State.load128, ha, hin]

theorem wp_xstore {m : MemOp} {r : XReg} {a : Addr} (ha : s.ea m = a) (hout : InRegions s.wr a 16)
    (k : ∀ s', Mupd s s' (s.mem.writeW a (s.xmm r)) → WP isa (.block is) s' Q) :
    WP isa (.block (.movdquStore m r :: is)) s Q := by
  refine WP.cons (s' := { s with mem := s.mem.writeW a (s.xmm r) }) ?_ (k _ ⟨rfl, rfl, rfl, rfl, rfl⟩)
  simp [reduceExec, State.store128, ha, hout]

theorem wp_xmovq {d : XReg} {r : Reg} (k : ∀ s', Xupd s s' d ((0 : BitVec 64) ++ s.gpr r) → WP isa (.block is) s' Q) :
    WP isa (.block (.xop (.movq d r) :: is)) s Q :=
  WP.cons rfl (k _ (Xupd.setXmm _ _ _))

theorem wp_xbin {op : XBinOp} {d r : XReg}
    (k : ∀ s', Xupd s s' d (op.eval (s.xmm d) (s.xmm r)) → WP isa (.block is) s' Q) :
    WP isa (.block (.xop (.bin op d r) :: is)) s Q :=
  WP.cons rfl (k _ (Xupd.setXmm _ _ _))

theorem wp_xshift {op : XShiftOp} {d : XReg} {n : BitVec 8}
    (k : ∀ s', Xupd s s' d (op.eval (s.xmm d) n) → WP isa (.block is) s' Q) :
    WP isa (.block (.xop (.shift op d n) :: is)) s Q :=
  WP.cons rfl (k _ (Xupd.setXmm _ _ _))

/-- The bit length `8·(r14 + 38)`, big-endian, in `rax`, keeping the SSE registers. -/
theorem wp_bits (k : ∀ s', Upd s s' .rax (bswap64 ((s.gpr .r14 + BitVec.signExtend 64 (38 : BitVec 32)) <<< 3)) →
      s'.xmm = s.xmm → WP isa (.block is) s' Q) :
    WP isa (.block (.mov .rax (.reg .r14) :: .alu .add .rax (.imm 38) :: .shift .shl .rax 3 :: .bswap .rax :: is)) s Q := by
  refine WP.cons rfl (WP.cons rfl (WP.cons rfl (WP.cons rfl (k _ ⟨?_, fun r h => ?_, rfl, rfl, rfl, rfl⟩ rfl))))
  · simp [State.setReg, arithFlags, State.setFlags]
  · simp [State.setReg, arithFlags, State.setFlags, h]

end

/-- Byte `i` of a byte-swapped quadword or doubleword. -/
theorem bswap64_byte (x : BitVec 64) {i : Nat} (hi : i < 8) :
    (bswap64 x).extractLsb' (8 * i) 8 = x.extractLsb' (8 * (7 - i)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, bswap64, BitVec.getLsbD_append]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp +arith [hj] <;> (try intro h) <;>
    (try exact absurd h (by omega))

theorem bswap32_byte (x : BitVec 32) {i : Nat} (hi : i < 4) :
    (bswap32 x).extractLsb' (8 * i) 8 = x.extractLsb' (8 * (3 - i)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, bswap32, BitVec.getLsbD_append]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> simp +arith [hj] <;>
    (try intro h) <;> (try exact absurd h (by omega))

theorem ofNat_shl (a n : Nat) (h : a * 2 ^ n < 2 ^ 64) : BitVec.ofNat 64 a <<< n = BitVec.ofNat 64 (a * 2 ^ n) := by
  apply BitVec.eq_of_toNat_eq
  have : a ≤ a * 2 ^ n := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n)
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (a := a) (by omega), Nat.mod_eq_of_lt h]

/-! ## Addresses -/

theorem ea_at (s : State) (b : Reg) (d : Nat) : s.ea (at_ b d) = s.gpr b + BitVec.ofNat 64 d :=
  Proof.Sha3.X86_64.ea_at s b d

theorem ea_ix (s : State) (b i : Reg) {d : Int} (n : Nat) (h : d = n) :
    s.ea (ix b i d) = s.gpr b + s.gpr i + BitVec.ofNat 64 n := by
  subst h; simp only [State.ea, ix, BitVec.mul_one]; rw [Proof.Sha3.X86_64.ofInt_natCast]

theorem ea_back (s : State) (b i : Reg) {d : Int} (hd : d = -8) {a : Nat} (ha : 8 ≤ a) (ha' : a < 2 ^ 32)
    (h : s.gpr i = BitVec.ofNat 64 a) : s.ea (ix b i d) = s.gpr b + BitVec.ofNat 64 (a - 8) := by
  simp only [State.ea, ix, BitVec.mul_one, h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

theorem add_ofNat (p : Addr) (a b : Nat) : p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem sx_ofNat {n : Nat} (h : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  have hm : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega_using [h]
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega_using [h]

/-! ## The entry state -/

open VG.Proof.SlhDsa.X86_64 (sha2Fam Thash4Pre thash4Changes msg outAt workLen)

section
variable (σ : State)

abbrev W : Addr := σ.gpr .r8
abbrev str : Nat := (σ.gpr .rsi).toNat
abbrev len : Nat := (σ.gpr .rdx).toNat
abbrev laneP (k : Nat) : Addr := σ.gpr .rdi + BitVec.ofNat 64 (k * str σ)
abbrev lanesR : Region := ⟨σ.gpr .rdi, 4 * str σ⟩
abbrev nb : Nat := nbOf (len σ)
/-- Byte `j` of the hash value after the key's block. -/
abbrev fmid (j : Nat) : Byte := σ.mem (W σ + BitVec.ofNat 64 (1600 + j))

end

variable {stk : Nat} {σ : State}

/-- The sizes. -/
structure Dims (σ : State) : Prop where
  len_lo : 64 ≤ len σ
  len_hi : len σ ≤ 608
  len16 : len σ % 16 = 0
  len_str : len σ ≤ str σ
  str_lo : 64 ≤ str σ
  lanes_fit : (σ.gpr .rdi).toNat + 4 * str σ ≤ 2 ^ 64
  work_fit : (W σ).toNat + workLen ≤ 2 ^ 64
  nb_lo : 1 ≤ nb σ
  nb_hi : nb σ ≤ 10
  nb_len : 64 * nb σ = len σ + 46 - (len σ + 46) % 64

theorem dims (hp : Thash4Pre sha2Fam 16 stk σ) : Dims σ := by
  have h1 : 16 + 48 ≤ len σ := hp.len_ok.1
  have h2 : len σ ≤ 16 + 592 := hp.len_ok.2.1
  have h5 : 16 + 32 + 16 ≤ str σ := hp.out_fit
  refine ⟨by omega, by omega, hp.len_ok.2.2, hp.len_le, by omega, hp.lanes_fit, hp.work_fit, ?_, ?_, ?_⟩ <;>
    simp only [nb, nbOf] <;> omega

theorem wr_work (hp : Thash4Pre sha2Fam 16 stk σ) {s : State} (hw : s.wr = σ.wr) {d k : Nat} (h : d + k ≤ workLen) :
    InRegions s.wr (W σ + BitVec.ofNat 64 d) k :=
  ⟨⟨W σ, workLen⟩, by rw [hw, hp.wr]; simp, Offset.contains_base _ h (by simp [workLen] at h ⊢; omega)⟩

theorem rw_work (hp : Thash4Pre sha2Fam 16 stk σ) {s : State} (hw : s.wr = σ.wr) {d k : Nat} (h : d + k ≤ workLen) :
    InRegions (s.rd ++ s.wr) (W σ + BitVec.ofNat 64 d) k :=
  let ⟨r, hr, hc⟩ := wr_work hp hw h; ⟨r, List.mem_append_right _ hr, hc⟩

theorem kstr_le {k : Nat} (hk : k < 4) : k * str σ + str σ ≤ 4 * str σ := by
  have := Nat.mul_le_mul_right (str σ) (show k + 1 ≤ 4 by omega)
  rw [Nat.succ_mul] at this; exact this

theorem laneP_off (k d : Nat) : laneP σ k + BitVec.ofNat 64 d = σ.gpr .rdi + BitVec.ofNat 64 (k * str σ + d) :=
  add_ofNat _ _ _

theorem wr_lane (hp : Thash4Pre sha2Fam 16 stk σ) {s : State} (hw : s.wr = σ.wr) {k d w : Nat} (hk : k < 4)
    (hd : d + w ≤ str σ) (hw0 : 0 < w) : InRegions s.wr (laneP σ k + BitVec.ofNat 64 d) w := by
  have := (dims hp).lanes_fit
  refine ⟨lanesR σ, by rw [hw, hp.wr]; simp, ?_⟩
  have h2 := kstr_le (σ := σ) hk
  rw [laneP_off]
  exact Offset.contains_base _ (by omega) (by omega)

theorem rd_lane (hp : Thash4Pre sha2Fam 16 stk σ) {s : State} (hw : s.wr = σ.wr) {k d w : Nat} (hk : k < 4)
    (hd : d + w ≤ str σ) (hw0 : 0 < w) : InRegions (s.rd ++ s.wr) (laneP σ k + BitVec.ofNat 64 d) w :=
  let ⟨r, hr, hc⟩ := wr_lane hp hw hk hd hw0; ⟨r, List.mem_append_right _ hr, hc⟩

/-- Byte `j` of message `k`. -/
theorem msg_getD (k : Nat) {j : Nat} (hj : j < len σ) :
    (msg σ k).getD j 0 = σ.mem (laneP σ k + BitVec.ofNat 64 j) := by
  simp [msg, Spec.Sha3.bytesAt, hj]

theorem length_msg (k : Nat) : (msg σ k).length = len σ := by simp [msg, Spec.Sha3.bytesAt]

theorem outAt_eq (hp : Thash4Pre sha2Fam 16 stk σ) (k : Nat) : outAt σ k = laneP σ k + BitVec.ofNat 64 48 := by
  simp only [outAt, hp.out_eq, laneP, str]
  rw [add_ofNat, add_ofNat, Nat.add_comm]

theorem out_sub (hp : Thash4Pre sha2Fam 16 stk σ) {k : Nat} (hk : k < 4) :
    Region.Sub ⟨outAt σ k, 16⟩ (lanesR σ) := by
  have hd := (dims hp).str_lo
  have h2 := kstr_le (σ := σ) hk
  rw [outAt_eq hp, laneP_off]
  exact Offset.sub_base _ (by omega)

/-! ## The invariant -/

/-- What holds from the prologue to the epilogue: the regions, `work` in
`r8`, `stride`, `len` and `nb` in `r13`–`r15`, the stack pointer, the
saved registers in `work[oSave]`, and the memory changed only where the
contract lets it. -/
structure Base (σ : State) (stk : Nat) (s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  r8 : s.gpr .r8 = W σ
  r13 : s.gpr .r13 = σ.gpr .rsi
  r14 : s.gpr .r14 = σ.gpr .rdx
  r15 : s.gpr .r15 = BitVec.ofNat 64 (nb σ)
  rsp : s.gpr .rsp = σ.gpr .rsp
  rbp : s.gpr .rbp = σ.gpr .rbp
  saved : ∀ i < 5, s.mem.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i)) 64 = σ.gpr (saved.getD i .rbx)
  frame : Frame (thash4Changes 16 stk σ) σ.mem s.mem

/-- A byte of `work` outside the regions the code changes but `work[0, 1600)`
is as it was on entry. -/
theorem table_byte (hp : Thash4Pre sha2Fam 16 stk σ) {s : State} (hb : Base σ stk s) {q : Nat}
    (h₁ : 1600 ≤ q) (h₂ : q < 2368) : s.mem (W σ + BitVec.ofNat 64 q) = σ.mem (W σ + BitVec.ofNat 64 q) := by
  have hd := dims hp
  refine hb.frame _ fun r hr hc => ?_
  simp only [thash4Changes, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  have hW : workLen = 2400 := rfl
  have hw : (⟨W σ, workLen⟩ : Region).Contains (W σ + BitVec.ofNat 64 q) 1 :=
    Offset.contains_base _ (by omega) (by omega)
  rcases hr with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
  · refine hp.lanes_work _ ?_ hw
    exact (out_sub hp hk) _ hc
  · simp only [Region.Contains] at hc; rw [Mem.sub_ofNat_toNat _ (by omega)] at hc; omega
  · simp only [Region.Contains] at hc
    rw [Offset.sub_toNat' _ (by omega) (by omega), ite_eq_right (by omega)] at hc; simp only [workLen] at hc; omega
  · exact hp.stk_work _ hc hw

/-- An offset of `p` outside a region at another offset. -/
theorem not_contains_off (p : Addr) {a n q : Nat} (h : q < a ∨ a + n ≤ q) (ha : a < 2 ^ 64) (hq : q < 2 ^ 64)
    (hn : a + n ≤ 2 ^ 64) : ¬ (⟨p + BitVec.ofNat 64 a, n⟩ : Region).Contains (p + BitVec.ofNat 64 q) 1 := by
  simp only [Region.Contains]; rw [Offset.sub_toNat' p ha hq]; split <;> omega

theorem setWidth32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]

/-! ## `build` -/

section Build

variable (σ) in
/-- What a part of `build` keeps and changes, from `s` to `t`: the registers but
`rax`, `rcx` and `rdx`, the regions, and the memory but `work[st]` and
`work[buf]`. -/
structure Keeps (st buf : Nat) (s t : State) : Prop where
  gpr : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  frame : Frame [⟨W σ + BitVec.ofNat 64 st, 32⟩, ⟨W σ + BitVec.ofNat 64 buf, 640⟩] s.mem t.mem

theorem Keeps.refl (st buf : Nat) (s : State) : Keeps σ st buf s s :=
  ⟨fun _ _ _ _ => rfl, rfl, rfl, Frame.refl _ _⟩

theorem Keeps.trans {st buf : Nat} {s t u : State} (h₁ : Keeps σ st buf s t) (h₂ : Keeps σ st buf t u) :
    Keeps σ st buf s u :=
  ⟨fun r a b c => (h₂.gpr r a b c).trans (h₁.gpr r a b c), h₂.rd.trans h₁.rd, h₂.wr.trans h₁.wr,
    h₁.frame.trans h₂.frame⟩

/-- Where `build` writes: the two hash values and blocks. -/
def Slots (st buf : Nat) : Prop := st = oSt ∧ buf = oBuf

theorem Slots.le {st buf : Nat} (h : Slots st buf) : st + 32 ≤ 1344 ∧ buf + 640 ≤ 1280 ∧ (st + 32 ≤ buf ∨ buf + 640 ≤ st) := by
  obtain ⟨rfl, rfl⟩ := h; decide

/-- A byte of a lane through a part of `build`. -/
theorem lane_keep (hp : Thash4Pre sha2Fam 16 stk σ) {st buf : Nat} (hsl : Slots st buf) {s t : State}
    (hk : Keeps σ st buf s t) {k j : Nat} (hk4 : k < 4) (hj : j < str σ) :
    t.mem (laneP σ k + BitVec.ofNat 64 j) = s.mem (laneP σ k + BitVec.ofNat 64 j) := by
  have hd := dims hp
  have hl := hd.lanes_fit
  have h2 := kstr_le (σ := σ) hk4
  have hsl' := hsl.le
  refine hk.frame _ fun r hr hc => ?_
  have hin : (lanesR σ).Contains (laneP σ k + BitVec.ofNat 64 j) 1 := by
    rw [laneP_off]; exact Offset.contains_base _ (by omega) (by omega)
  have hW := hd.work_fit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hp.lanes_work _ hin (Offset.sub_base _ (k := workLen) (by simp only [workLen]; omega) _ hc)
  · exact hp.lanes_work _ hin (Offset.sub_base _ (k := workLen) (by simp only [workLen]; omega) _ hc)

/-- A byte of the table through a part of `build`. -/
theorem table_keep (hp : Thash4Pre sha2Fam 16 stk σ) {st buf : Nat} (hsl : Slots st buf) {s t : State}
    (hk : Keeps σ st buf s t) {q : Nat} (h₁ : 1600 ≤ q) (h₂ : q < 2368) :
    t.mem (W σ + BitVec.ofNat 64 q) = s.mem (W σ + BitVec.ofNat 64 q) := by
  have hW := (dims hp).work_fit
  have hsl' := hsl.le
  refine hk.frame _ fun r hr hc => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact not_contains_off _ (by omega) (by omega) (by omega) (by omega) hc
  · exact not_contains_off _ (by omega) (by omega) (by omega) (by omega) hc

/-- `midCopy st`: the hash value after the key's block to `work[st]`. -/
theorem midCopy_ok (hp : Thash4Pre sha2Fam 16 stk σ) {s : State} (hb : Base σ stk s) {st buf : Nat}
    (hsl : Slots st buf) : ∀ i ≤ 2, WP isa (.block ((List.range i).flatMap fun i =>
        [.movdquLoad .xmm0 (at_ .r8 (oMid + 16 * i)), .movdquStore (at_ .r8 (st + 16 * i)) .xmm0])) s
      (fun t => Keeps σ st buf s t ∧ Cont t.mem (W σ + BitVec.ofNat 64 st) (fmid σ) (16 * i)) := by
  have hW := (dims hp).work_fit
  have hsl' := hsl.le
  intro i
  induction i with
  | zero => intro _; exact WP.block_nil ⟨Keeps.refl _ _ _, cont_zero _ _ _⟩
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun t ⟨hk, c⟩ => ?_)
    refine wp_xload (a := W σ + BitVec.ofNat 64 (1600 + 16 * i))
      (by rw [ea_at, hk.gpr _ (by decide) (by decide) (by decide), hb.r8]; rfl)
      (by rw [hk.rd, hk.wr, hb.rd, hb.wr]; exact rw_work hp rfl (by simp only [workLen]; omega)) fun t₁ u₁ => ?_
    refine wp_xstore (a := (W σ + BitVec.ofNat 64 st) + BitVec.ofNat 64 (16 * i))
      (by rw [ea_at, u₁.gpr, hk.gpr _ (by decide) (by decide) (by decide), hb.r8, add_ofNat])
      (by rw [u₁.wr, hk.wr, hb.wr, add_ofNat]; exact wr_work hp rfl (by simp only [workLen]; omega))
      fun t₂ u₂ => WP.block_nil ⟨⟨fun r a b c => ?_, by rw [u₂.rd, u₁.rd, hk.rd], by rw [u₂.wr, u₁.wr, hk.wr], ?_⟩, ?_⟩
    · rw [u₂.gpr, u₁.gpr, hk.gpr r a b c]
    · rw [u₂.mem, u₁.mem]
      exact hk.frame.writeW (List.mem_cons_self ..) _
        (by rw [add_ofNat]; exact Offset.contains _ (by omega) (by omega) (by omega))
    · rw [u₂.mem, u₁.xmm, u₁.mem]
      refine cont_writeW128 c (by omega) fun j hj => ?_
      rw [byte_readW128 _ _ hj, add_ofNat, table_keep hp hsl hk (by omega) (by omega),
        table_byte hp hb (by omega) (by omega), fmid, Nat.add_assoc]

theorem buf_contains (hp : Thash4Pre sha2Fam 16 stk σ) {st buf : Nat} (hsl : Slots st buf) {o n : Nat}
    (h : o + n ≤ 640) : (⟨W σ + BitVec.ofNat 64 buf, 640⟩ : Region).Contains (W σ + BitVec.ofNat 64 buf + BitVec.ofNat 64 o) n := by
  have hW := (dims hp).work_fit
  have hsl' := hsl.le
  rw [add_ofNat]; exact Offset.contains _ (by omega) (by omega) (by omega)

/-- A store to `work[buf]` within the part of `build` from `s`. -/
theorem keeps_store (hp : Thash4Pre sha2Fam 16 stk σ) {st buf : Nat} (hsl : Slots st buf) {s t u : State}
    (hkt : Keeps σ st buf s t) (hst : Cont t.mem (W σ + BitVec.ofNat 64 st) (fmid σ) 32) {o w : Nat}
    {v : BitVec w} (h : o + w / 8 ≤ 640) (hu : Mupd t u (t.mem.writeW (W σ + BitVec.ofNat 64 buf + BitVec.ofNat 64 o) v)) :
    Keeps σ st buf s u ∧ Cont u.mem (W σ + BitVec.ofNat 64 st) (fmid σ) 32 := by
  have hW := (dims hp).work_fit
  have hsl' := hsl.le
  refine ⟨⟨fun r a b c => by rw [hu.gpr, hkt.gpr r a b c], by rw [hu.rd, hkt.rd], by rw [hu.wr, hkt.wr], ?_⟩, ?_⟩
  · rw [hu.mem]
    exact hkt.frame.writeW (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ (buf_contains hp hsl h)
  · rw [hu.mem]
    refine cont_writeW_sep hst ?_ (by omega)
    rw [add_ofNat]; exact Offset.sep _ (by omega) (by omega) (by omega)

/-- A write of `rax`, `rcx` or `rdx` within the part of `build` from `s`. -/
theorem keeps_upd {st buf : Nat} {s t u : State} (hkt : Keeps σ st buf s t) {d : Reg} {v : BitVec 64}
    (hu : Upd t u d v) (hd : d = .rax ∨ d = .rcx ∨ d = .rdx) : Keeps σ st buf s u ∧ u.mem = t.mem :=
  ⟨⟨fun r a b c => by
      rw [hu.other r (by rcases hd with rfl | rfl | rfl <;> with_reducible assumption), hkt.gpr r a b c],
    by rw [hu.rd, hkt.rd], by rw [hu.wr, hkt.wr], by rw [hu.mem]; exact hkt.frame⟩, hu.mem⟩

/-- A write of an SSE register within the part of `build` from `s`. -/
theorem keeps_xupd {st buf : Nat} {s t u : State} (hkt : Keeps σ st buf s t) {d : XReg} {v : BitVec 128}
    (hu : Xupd t u d v) : Keeps σ st buf s u :=
  ⟨fun r a b c => by rw [hu.gpr, hkt.gpr r a b c], by rw [hu.rd, hkt.rd], by rw [hu.wr, hkt.wr],
    by rw [hu.mem]; exact hkt.frame⟩

/-- Byte `j` of lane `k`'s message, through a part of `build` from `s`, at which the lane was as on entry. -/
theorem lane_at (hp : Thash4Pre sha2Fam 16 stk σ) {st buf : Nat} (hsl : Slots st buf) {s t : State}
    {k : Nat} (hk4 : k < 4) (hl : ∀ j < len σ, s.mem (laneP σ k + BitVec.ofNat 64 j) = σ.mem (laneP σ k + BitVec.ofNat 64 j))
    (hkt : Keeps σ st buf s t) {j : Nat} (hj : j < len σ) :
    t.mem (laneP σ k + BitVec.ofNat 64 j) = (msg σ k).getD j 0 := by
  have h := (dims hp).len_str
  rw [lane_keep hp hsl hkt hk4 (by omega), hl j hj, msg_getD k hj]

theorem tb_adrs (X : List Byte) {j : Nat} (hj : j < 22) : tb X j = X.getD (adrsIdx j) 0 := by
  simp only [tb, ite_eq_left hj]

theorem ofNat_zero (p : Addr) : p + BitVec.ofNat 64 0 = p := by
  simp

/-- `head L buf`: the first 16 bytes of `ADRSᶜ` of the lane at `L` to `work[buf]`. -/
theorem head_ok (hp : Thash4Pre sha2Fam 16 stk σ) {s : State} (hb : Base σ stk s) {st buf : Nat}
    (hsl : Slots st buf) {L : Reg} (hL : L ≠ .rax ∧ L ≠ .rcx ∧ L ≠ .rdx) {k : Nat} (hk4 : k < 4)
    (hLk : s.gpr L = laneP σ k)
    (hl : ∀ j < len σ, s.mem (laneP σ k + BitVec.ofNat 64 j) = σ.mem (laneP σ k + BitVec.ofNat 64 j))
    {t : State} (hkt : Keeps σ st buf s t) (hct : Cont t.mem (W σ + BitVec.ofNat 64 st) (fmid σ) 32) :
    WP isa (.block (head L buf)) t (fun u => Keeps σ st buf s u ∧
      Cont u.mem (W σ + BitVec.ofNat 64 st) (fmid σ) 32 ∧ Cont u.mem (W σ + BitVec.ofNat 64 buf) (tb (msg σ k)) 16) := by
  have hd := dims hp
  have hW := hd.work_fit
  have hlen := hd.len_lo
  have hstr := hd.len_str
  have hsl' := hsl.le
  have hL' : t.gpr L = laneP σ k := by rw [hkt.gpr L hL.1 hL.2.1 hL.2.2, hLk]
  have hr8 : t.gpr .r8 = W σ := by rw [hkt.gpr _ (by decide) (by decide) (by decide), hb.r8]
  have hwt : t.wr = σ.wr := by rw [hkt.wr, hb.wr]
  have hrt : t.rd = σ.rd := by rw [hkt.rd, hb.rd]
  simp only [head]
  refine wp_movzx8 (a := laneP σ k + BitVec.ofNat 64 19) (by rw [ea_at, hL'])
    (by rw [hrt, hwt]; exact rd_lane hp rfl hk4 (by omega) (by omega)) fun t₁ u₁ => ?_
  refine wp_movm (a := laneP σ k + BitVec.ofNat 64 24) (by rw [ea_at, u₁.other _ hL.1, hL'])
    (by rw [u₁.rd, u₁.wr, hrt, hwt]; exact rd_lane hp rfl hk4 (by omega) (by omega)) fun t₂ u₂ => ?_
  refine wp_xmovq fun t₃ u₃ => wp_xmovq fun t₄ u₄ => wp_xshift fun t₅ u₅ => wp_xbin fun t₆ u₆ => ?_
  have k₂ := (keeps_upd (keeps_upd hkt u₁ (.inl rfl)).1 u₂ (.inr (.inr rfl))).1
  have k₆ := keeps_xupd (keeps_xupd (keeps_xupd (keeps_xupd k₂ u₃) u₄) u₅) u₆
  have m₆ : t₆.mem = t.mem := by rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  refine wp_xload (a := laneP σ k + BitVec.ofNat 64 26)
    (by rw [ea_at, k₆.gpr L hL.1 hL.2.1 hL.2.2, hLk])
    (by rw [k₆.rd, k₆.wr, hb.rd, hb.wr]; exact rd_lane hp rfl hk4 (by omega) (by omega)) fun t₇ u₇ => ?_
  refine wp_xshift fun t₈ u₈ => wp_xshift fun t₉ u₉ => wp_xbin fun t₁₀ u₁₀ => ?_
  have k₁₀ := keeps_xupd (keeps_xupd (keeps_xupd (keeps_xupd k₆ u₇) u₈) u₉) u₁₀
  have m₁₀ : t₁₀.mem = t.mem := by rw [u₁₀.mem, u₉.mem, u₈.mem, u₇.mem, m₆]
  refine wp_xstore (a := W σ + BitVec.ofNat 64 buf + BitVec.ofNat 64 0)
    (by rw [ea_at, k₁₀.gpr _ (by decide) (by decide) (by decide), hb.r8, ofNat_zero])
    (by rw [k₁₀.wr, hb.wr, add_ofNat]; exact wr_work hp rfl (by simp only [workLen]; omega)) fun t₁₁ u₁₁ => ?_
  obtain ⟨k₁₁, c₁₁⟩ := keeps_store hp hsl k₁₀ (by rw [m₁₀]; exact hct) (o := 0) (by omega) u₁₁
  refine WP.block_nil ⟨k₁₁, c₁₁, ?_⟩
  have at_ : ∀ {j}, j < len σ → t.mem (laneP σ k + BitVec.ofNat 64 j) = (msg σ k).getD j 0 :=
    fun h => lane_at hp hsl hk4 hl hkt h
  have x : t₁₀.xmm .xmm0 = ((0 : BitVec 64) ++ (t.mem (laneP σ k + BitVec.ofNat 64 19)).setWidth 64) |||
      ((0 : BitVec 64) ++ t.mem.readW (laneP σ k + BitVec.ofNat 64 24) 64) <<< (8 * 1) |||
      ((t.mem.readW (laneP σ k + BitVec.ofNat 64 26) 128) >>> (8 * 9)) <<< (8 * 9) := by
    rw [u₁₀.xmm, u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), u₆.xmm,
      u₅.other _ (by decide), u₄.other _ (by decide), u₃.xmm, u₅.xmm, u₄.xmm, u₉.xmm, u₈.xmm, u₇.xmm, m₆, u₃.gpr, u₂.gpr,
      u₂.other _ (by decide), u₁.gpr, u₁.mem]
    rfl
  rw [u₁₁.mem, m₁₀, x]
  refine cont_writeW128 (cont_zero _ _ _) (by omega) fun i hi => ?_
  rw [byte_or, byte_or, byte_shl _ hi, byte_shl _ hi, byte_movq _ hi, Nat.zero_add, tb_adrs _ (by omega)]
  by_cases h0 : i = 0
  · subst h0
    rw [show adrsIdx 0 = 19 from rfl, ← at_ (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]; intro _; omega
  have z : ((t.mem (laneP σ k + BitVec.ofNat 64 19)).setWidth 64).extractLsb' (8 * i) 8 = 0 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge _ _ (show 8 ≤ 8 * i + j by omega)]
    simp
  rw [z, ite_self, ite_eq_right (show ¬ i < 1 by omega), byte_movq _ (by omega), zero_or]
  by_cases h9 : i < 9
  · rw [ite_eq_left h9, ite_eq_left (by omega), byte_readW64 _ _ (by omega), add_ofNat, at_ (by omega), or_zero]
    simp only [adrsIdx, h0, h9, ite_true, ite_false]; congr 1; omega
  · rw [ite_eq_right h9, ite_eq_right (by omega), zero_or, byte_shr, byte_readW128 _ _ (by omega), add_ofNat,
      at_ (by omega)]
    simp only [adrsIdx, h0, h9, ite_false]
    by_cases h : i = 9
    · subst h; rfl
    · rw [ite_eq_right h]; congr 1; omega

theorem sub_beq_zero {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b == 0) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0 := fun e => h (by
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
      rw [show (0 : BitVec 64).toNat = 0 from rfl] at this; omega)
    have e : (BitVec.ofNat 64 a - BitVec.ofNat 64 b == 0) = false := by simpa using this
    rw [e]; simp [h]

theorem ofNat_add16 (a : Nat) : BitVec.ofNat 64 a + BitVec.signExtend 64 (16 : BitVec 32) = BitVec.ofNat 64 (a + 16) := by
  rw [show BitVec.signExtend 64 (16 : BitVec 32) = BitVec.ofNat 64 16 by decide, ← BitVec.ofNat_add]

theorem tb_msg (X : List Byte) {j : Nat} (h₁ : 10 ≤ j) (h₂ : j < X.length - 26) (h : 48 ≤ X.length) :
    tb X j = X.getD (26 + j) 0 := by
  by_cases c : j < 22
  · rw [tb_adrs _ c]
    simp only [adrsIdx, show ¬ j = 0 by omega, show ¬ j < 9 by omega, show ¬ j = 9 by omega, ite_false]
  · simp only [tb, ite_eq_right c, ite_eq_left h₂]

/-- `msgCopy L buf`: what follows in `ADRSᶜ` and the message, but its last six bytes. -/
theorem msgCopy_ok (hp : Thash4Pre sha2Fam 16 stk σ) {s : State} (hb : Base σ stk s) {st buf : Nat}
    (hsl : Slots st buf) {L : Reg} (hL : L ≠ .rax ∧ L ≠ .rcx ∧ L ≠ .rdx) {k : Nat} (hk4 : k < 4)
    (hLk : s.gpr L = laneP σ k)
    (hl : ∀ j < len σ, s.mem (laneP σ k + BitVec.ofNat 64 j) = σ.mem (laneP σ k + BitVec.ofNat 64 j))
    {t : State} (hkt : Keeps σ st buf s t) (hct : Cont t.mem (W σ + BitVec.ofNat 64 st) (fmid σ) 32)
    (hbt : Cont t.mem (W σ + BitVec.ofNat 64 buf) (tb (msg σ k)) 16) :
    WP isa (msgCopy L buf) t (fun u => Keeps σ st buf s u ∧
      Cont u.mem (W σ + BitVec.ofNat 64 st) (fmid σ) 32 ∧
      Cont u.mem (W σ + BitVec.ofNat 64 buf) (tb (msg σ k)) (len σ - 32) ∧ u.gpr .rcx = BitVec.ofNat 64 (len σ - 32)) := by
  have hd := dims hp
  have hW := hd.work_fit
  have hlen := hd.len_lo
  have hlen' := hd.len_hi
  have h16 := hd.len16
  have hstr := hd.len_str
  have hsl' := hsl.le
  have hX := length_msg (σ := σ) k
  simp only [msgCopy]
  refine WP.seq (Steps.wp_mov fun t₁ u₁ => wp_subi fun t₂ u₂ => Steps.wp_mov32i fun t₃ u₃ => WP.block_nil ?_)
  obtain ⟨k₁, m₁⟩ := keeps_upd hkt u₁ (.inr (.inr rfl))
  obtain ⟨k₂, m₂⟩ := keeps_upd k₁ u₂ (.inr (.inr rfl))
  obtain ⟨k₃, m₃⟩ := keeps_upd k₂ u₃ (.inr (.inl rfl))
  have hrdx : t₃.gpr .rdx = BitVec.ofNat 64 (len σ - 32) := by
    rw [u₃.other _ (by decide), u₂.gpr, u₁.gpr, hkt.gpr _ (by decide) (by decide) (by decide), hb.r14,
      show BitVec.signExtend 64 (32 : BitVec 32) = BitVec.ofNat 64 32 by decide]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; simp only [len] at hlen hlen' ⊢; omega
  -- the loop: `n` times 16 bytes left
  refine WP.loop (M := isa) (fun (n : Nat) (u : State) => 0 < n ∧ 16 * n + 48 ≤ len σ ∧ Keeps σ st buf s u ∧
      Cont u.mem (W σ + BitVec.ofNat 64 st) (fmid σ) 32 ∧
      Cont u.mem (W σ + BitVec.ofNat 64 buf) (tb (msg σ k)) (len σ - 32 - 16 * n) ∧
      u.gpr .rcx = BitVec.ofNat 64 (len σ - 32 - 16 * n) ∧ u.gpr .rdx = BitVec.ofNat 64 (len σ - 32))
    ?_ ((len σ - 48) / 16) t₃ ⟨by omega, by omega, k₃, by rw [m₃, m₂, m₁]; exact hct,
      by rw [show len σ - 32 - 16 * ((len σ - 48) / 16) = 16 by omega, m₃, m₂, m₁]; exact hbt,
      by rw [show len σ - 32 - 16 * ((len σ - 48) / 16) = 16 by omega, u₃.gpr]; rfl, hrdx⟩
  intro n u ⟨hn0, hn, ku, cu, bu, hcx, hdx⟩
  generalize hc : len σ - 32 - 16 * n = c at bu hcx
  have hLu : u.gpr L = laneP σ k := by rw [ku.gpr L hL.1 hL.2.1 hL.2.2, hLk]
  have hr8 : u.gpr .r8 = W σ := by rw [ku.gpr _ (by decide) (by decide) (by decide), hb.r8]
  refine wp_xload (a := laneP σ k + BitVec.ofNat 64 (26 + c))
    (by rw [ea_ix _ _ _ (d := 26) 26 rfl, hLu, hcx, add_ofNat, Nat.add_comm])
    (by rw [ku.rd, ku.wr, hb.rd, hb.wr]; exact rd_lane hp rfl hk4 (by omega) (by omega)) fun u₁ v₁ => ?_
  have k₁ := keeps_xupd ku v₁
  refine wp_xstore (a := W σ + BitVec.ofNat 64 buf + BitVec.ofNat 64 c)
    (by rw [ea_ix _ _ _ (d := (buf : Int)) buf rfl, v₁.gpr, hr8, hcx, add_ofNat, add_ofNat, Nat.add_comm])
    (by rw [k₁.wr, hb.wr, add_ofNat]; exact wr_work hp rfl (by simp only [workLen]; omega)) fun u₂ v₂ => ?_
  obtain ⟨k₂, c₂⟩ := keeps_store hp hsl k₁ (by rw [v₁.mem]; exact cu) (o := c) (by omega) v₂
  have b₂ : Cont u₂.mem (W σ + BitVec.ofNat 64 buf) (tb (msg σ k)) (c + 16) := by
    rw [v₂.mem, v₁.xmm, v₁.mem]
    refine cont_writeW128 bu (by omega) fun i hi => ?_
    rw [byte_readW128 _ _ hi, add_ofNat, lane_at hp hsl hk4 hl ku (by omega),
      tb_msg _ (by omega) (by rw [hX]; omega) (by omega), Nat.add_assoc]
  refine Steps.wp_addi fun u₃ v₃ => Steps.wp_cmp fun u₄ g₄ m₄ r₄ w₄ _ _ z₄ => WP.block_nil ?_
  obtain ⟨k₃, m₃⟩ := keeps_upd k₂ v₃ (.inr (.inl rfl))
  have hcx₃ : u₃.gpr .rcx = BitVec.ofNat 64 (c + 16) := by rw [v₃.gpr, v₂.gpr, v₁.gpr, hcx, ofNat_add16]
  have hdx₃ : u₃.gpr .rdx = BitVec.ofNat 64 (len σ - 32) := by rw [v₃.other _ (by decide), v₂.gpr, v₁.gpr, hdx]
  have k₄ : Keeps σ st buf s u₄ := ⟨fun r a b c => by rw [g₄, k₃.gpr r a b c], by rw [r₄, k₃.rd], by rw [w₄, k₃.wr],
    by rw [m₄]; exact k₃.frame⟩
  have hz : isa.eval .ne u₄ = some (!decide (c + 16 = len σ - 32)) := by
    show u₄.zf.map (!·) = _
    rw [z₄, hcx₃, hdx₃, sub_beq_zero (by omega) (by omega)]; rfl
  by_cases he : c + 16 = len σ - 32
  · refine .inl ⟨by rw [hz, he]; simp, k₄, by rw [m₄, m₃]; exact c₂, ?_, by rw [g₄, hcx₃, he]⟩
    rw [m₄, m₃, ← he]; exact b₂
  · refine .inr ⟨by rw [hz]; simp [he], n - 1, by omega, by omega, by omega, k₄, by rw [m₄, m₃]; exact c₂, ?_, ?_, ?_⟩
    · rw [m₄, m₃, show len σ - 32 - 16 * (n - 1) = c + 16 by omega]; exact b₂
    · rw [g₄, hcx₃, show len σ - 32 - 16 * (n - 1) = c + 16 by omega]
    · rw [g₄, hdx₃]

theorem tb_pad (X : List Byte) {j : Nat} (h₁ : X.length - 26 < j) (h₂ : j < 64 * nbOf X.length - 8)
    (h₃ : 22 ≤ j) : tb X j = 0 := by
  simp only [tb, ite_eq_right (show ¬ j < 22 by omega), ite_eq_right (show ¬ j < X.length - 26 by omega),
    ite_eq_right (show ¬ j = X.length - 26 by omega), ite_eq_left h₂]

theorem tb_80 (X : List Byte) (h : 48 ≤ X.length) : tb X (X.length - 26) = 0x80 := by
  simp only [tb, ite_eq_right (show ¬ X.length - 26 < 22 by omega), ite_eq_right (Nat.lt_irrefl _), ite_true]

theorem tb_len (X : List Byte) {j : Nat} (h₁ : 64 * nbOf X.length - 8 ≤ j) (h₂ : X.length - 26 < j) (h₃ : 22 ≤ j) :
    tb X j = (BitVec.ofNat 64 (8 * (X.length + 38))).extractLsb' (8 * (64 * nbOf X.length - 1 - j)) 8 := by
  simp only [tb, ite_eq_right (show ¬ j < 22 by omega), ite_eq_right (show ¬ j < X.length - 26 by omega),
    ite_eq_right (show ¬ j = X.length - 26 by omega), ite_eq_right (show ¬ j < 64 * nbOf X.length - 8 by omega)]

theorem byte_0x80 {i : Nat} (hi : i < 8) :
    ((0x80 : BitVec 64) <<< 48).extractLsb' (8 * i) 8 = if i = 6 then 0x80 else 0 :=
  (by decide : ∀ i < 8, ((0x80 : BitVec 64) <<< 48).extractLsb' (8 * i) 8 = if i = 6 then 0x80 else 0) i hi

/-- What `padding` stores at `c`: the blocks' bytes, with zeros for the bit length. -/
abbrev Next (σ : State) (k c : Nat) (v : BitVec 128) : Prop :=
  ∀ i < 16, byte v i = if c + i < 64 * nb σ - 8 then tb (msg σ k) (c + i) else 0

/-- `padding L buf`: the message's last bytes and SHA-256's padding, to the end
of the last block (`64 · nb` bytes). -/
theorem padding_ok (hp : Thash4Pre sha2Fam 16 stk σ) {s : State} (hb : Base σ stk s) {st buf : Nat}
    (hsl : Slots st buf) {L : Reg} (hL : L ≠ .rax ∧ L ≠ .rcx ∧ L ≠ .rdx) {k : Nat} (hk4 : k < 4)
    (hLk : s.gpr L = laneP σ k)
    (hl : ∀ j < len σ, s.mem (laneP σ k + BitVec.ofNat 64 j) = σ.mem (laneP σ k + BitVec.ofNat 64 j))
    {t : State} (hkt : Keeps σ st buf s t) (hct : Cont t.mem (W σ + BitVec.ofNat 64 st) (fmid σ) 32)
    (hbt : Cont t.mem (W σ + BitVec.ofNat 64 buf) (tb (msg σ k)) (len σ - 32))
    (hcx : t.gpr .rcx = BitVec.ofNat 64 (len σ - 32)) :
    WP isa (padding L buf) t (fun u => Keeps σ st buf s u ∧
      Cont u.mem (W σ + BitVec.ofNat 64 st) (fmid σ) 32 ∧
      Cont u.mem (W σ + BitVec.ofNat 64 buf) (tb (msg σ k)) (64 * nb σ)) := by
  have hd := dims hp
  have hW := hd.work_fit
  have hlen := hd.len_lo
  have hlen' := hd.len_hi
  have h16 := hd.len16
  have hstr := hd.len_str
  have hnl := hd.nb_len
  have hn1 := hd.nb_lo
  have hn10 := hd.nb_hi
  have hnb : nbOf (len σ) = (len σ + 46) / 64 := rfl
  have hsl' := hsl.le
  have hX := length_msg (σ := σ) k
  have hL' : t.gpr L = laneP σ k := by rw [hkt.gpr L hL.1 hL.2.1 hL.2.2, hLk]
  have hr14 : t.gpr .r14 = BitVec.ofNat 64 (len σ) := by
    rw [hkt.gpr _ (by decide) (by decide) (by decide), hb.r14, len, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hr15 : t.gpr .r15 = BitVec.ofNat 64 (nb σ) := by rw [hkt.gpr _ (by decide) (by decide) (by decide), hb.r15]
  simp only [padding]
  refine WP.seq (wp_movm (a := laneP σ k + BitVec.ofNat 64 (len σ - 8))
    (by rw [ea_back _ _ _ rfl (by omega) (by omega) hr14, hL'])
    (by rw [hkt.rd, hkt.wr, hb.rd, hb.wr]; exact rd_lane hp rfl hk4 (by omega) (by omega)) fun t₁ u₁ => ?_)
  refine wp_shr (by omega) (by omega) fun t₂ u₂ => Steps.wp_mov32i fun t₃ u₃ => wp_shl (by omega) (by omega) fun t₄ u₄ =>
    wp_or fun t₅ u₅ => Steps.wp_mov fun t₆ u₆ => wp_shl (by omega) (by omega) fun t₇ u₇ => wp_subi fun t₈ u₈ =>
    Steps.wp_cmp fun t₉ g₉ m₉ r₉ w₉ _ _ z₉ => wp_xmovq fun t₀ u₀ => WP.block_nil ?_
  have k₈ := (keeps_upd (keeps_upd (keeps_upd (keeps_upd (keeps_upd (keeps_upd (keeps_upd (keeps_upd hkt u₁ (.inl rfl)).1
    u₂ (.inl rfl)).1 u₃ (.inr (.inr rfl))).1 u₄ (.inr (.inr rfl))).1 u₅ (.inl rfl)).1 u₆ (.inr (.inr rfl))).1
    u₇ (.inr (.inr rfl))).1 u₈ (.inr (.inr rfl))).1
  have k₉ : Keeps σ st buf s t₉ := ⟨fun r a b c => by rw [g₉, k₈.gpr r a b c], by rw [r₉, k₈.rd], by rw [w₉, k₈.wr],
    by rw [m₉]; exact k₈.frame⟩
  have k₀ := keeps_xupd k₉ u₀
  have m₀ : t₀.mem = t.mem := by rw [u₀.mem, m₉, u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have cx₈ : t₈.gpr .rcx = BitVec.ofNat 64 (len σ - 32) := by
    rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide),
      u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hcx]
  have dx₈ : t₈.gpr .rdx = BitVec.ofNat 64 (64 * nb σ - 16) := by
    rw [u₈.gpr, u₇.gpr, u₆.gpr, u₅.other _ (by decide),
      u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hr15,
      ofNat_shl _ _ (by omega), show BitVec.signExtend 64 (16 : BitVec 32) = BitVec.ofNat 64 16 by decide]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have x₀ : Next σ k (len σ - 32) (t₀.xmm .xmm0) := fun i hi => by
    rw [u₀.xmm, g₉, u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, u₄.gpr, u₃.gpr,
      u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.gpr, byte_movq _ hi]
    by_cases c : i < 8
    · rw [ite_eq_left c, BitVec.extractLsb'_or, byte64_shr16, show (128 : BitVec 32).setWidth 64 = 0x80 from rfl, byte_0x80 c]
      by_cases c6 : i < 6
      · rw [ite_eq_left c6, ite_eq_right (show ¬ i = 6 by omega), ite_eq_left (by omega), byte_readW64 _ _ (by omega),
          add_ofNat, lane_at hp hsl hk4 hl hkt (by omega), tb_msg _ (by omega) (by rw [hX]; omega) (by omega), or_zero]
        congr 1; omega
      · rw [ite_eq_right c6, zero_or]
        by_cases c7 : i = 6
        · subst c7
          rw [ite_eq_left rfl, ite_eq_left (by omega), show len σ - 32 + 6 = (msg σ k).length - 26 by omega, tb_80 _ (by omega)]
        · rw [ite_eq_right c7]
          split
          · rw [tb_pad _ (by omega) (by rw [hX]; omega) (by omega)]
          · rfl
    · rw [ite_eq_right c]
      split
      · rw [tb_pad _ (by omega) (by rw [hX]; omega) (by omega)]
      · rfl
  have hz : isa.eval .ne t₀ = some (!decide (len σ - 32 = 64 * nb σ - 16)) := by
    show t₀.zf.map (!·) = _
    rw [u₀.zf, z₉, cx₈, dx₈, sub_beq_zero (by omega) (by omega)]; rfl
  have cx₀ : t₀.gpr .rcx = BitVec.ofNat 64 (len σ - 32) := by rw [u₀.gpr, g₉, cx₈]
  have dx₀ : t₀.gpr .rdx = BitVec.ofNat 64 (64 * nb σ - 16) := by rw [u₀.gpr, g₉, dx₈]
  refine WP.seq (WP.mono (Q := fun (u : State) => Keeps σ st buf s u ∧ Cont u.mem (W σ + BitVec.ofNat 64 st) (fmid σ) 32 ∧
      Cont u.mem (W σ + BitVec.ofNat 64 buf) (tb (msg σ k)) (64 * nb σ - 16) ∧
      u.gpr .rcx = BitVec.ofNat 64 (64 * nb σ - 16) ∧ Next σ k (64 * nb σ - 16) (u.xmm .xmm0)) ?_
    fun u ⟨ku, cu, bu, hcu, xu⟩ => ?_)
  · refine WP.ite _ hz (fun hT => ?_) (fun hF => WP.block_nil ?_)
    · have hT' : ¬ len σ - 32 = 64 * nb σ - 16 := fun h => by simp [h] at hT
      -- `n` times 16 bytes before the last 16
      refine WP.loop (M := isa) (fun (n : Nat) (u : State) => 0 < n ∧ 16 * n + 16 + (len σ - 32) ≤ 64 * nb σ ∧
          Keeps σ st buf s u ∧ Cont u.mem (W σ + BitVec.ofNat 64 st) (fmid σ) 32 ∧
          Cont u.mem (W σ + BitVec.ofNat 64 buf) (tb (msg σ k)) (64 * nb σ - 16 - 16 * n) ∧
          u.gpr .rcx = BitVec.ofNat 64 (64 * nb σ - 16 - 16 * n) ∧ u.gpr .rdx = BitVec.ofNat 64 (64 * nb σ - 16) ∧
          Next σ k (64 * nb σ - 16 - 16 * n) (u.xmm .xmm0)) ?_ ((64 * nb σ - 16 - (len σ - 32)) / 16) t₀ ?_
      · intro n u ⟨hn, hn', ku, cu, bu, hcxu, hdxu, xu⟩
        generalize hc : 64 * nb σ - 16 - 16 * n = c at bu hcxu xu
        have hr8u : u.gpr .r8 = W σ := by rw [ku.gpr _ (by decide) (by decide) (by decide), hb.r8]
        refine wp_xstore (a := W σ + BitVec.ofNat 64 buf + BitVec.ofNat 64 c)
          (by rw [ea_ix _ _ _ (d := (buf : Int)) buf rfl, hr8u, hcxu, add_ofNat, add_ofNat, Nat.add_comm])
          (by rw [ku.wr, hb.wr, add_ofNat]; exact wr_work hp rfl (by simp only [workLen]; omega)) fun u₁ v₁ => ?_
        obtain ⟨k₁', c₁'⟩ := keeps_store hp hsl ku cu (o := c) (by omega) v₁
        have b₁ : Cont u₁.mem (W σ + BitVec.ofNat 64 buf) (tb (msg σ k)) (c + 16) := by
          rw [v₁.mem]
          exact cont_writeW128 bu (by omega) fun i hi => by rw [xu i hi, ite_eq_left (by omega)]
        refine Steps.wp_addi fun u₂ v₂ => Steps.wp_cmp fun u₃ g₃ m₃ r₃ w₃ _ _ z₃ => wp_xbin fun u₄ v₄ => WP.block_nil ?_
        obtain ⟨k₂', m₂'⟩ := keeps_upd k₁' v₂ (.inr (.inl rfl))
        have k₃' : Keeps σ st buf s u₃ := ⟨fun r a b c => by rw [g₃, k₂'.gpr r a b c], by rw [r₃, k₂'.rd],
          by rw [w₃, k₂'.wr], by rw [m₃]; exact k₂'.frame⟩
        have k₄' := keeps_xupd k₃' v₄
        have m₄' : u₄.mem = u₁.mem := by rw [v₄.mem, m₃, m₂']
        have cx₂ : u₂.gpr .rcx = BitVec.ofNat 64 (c + 16) := by rw [v₂.gpr, v₁.gpr, hcxu, ofNat_add16]
        have dx₂ : u₂.gpr .rdx = BitVec.ofNat 64 (64 * nb σ - 16) := by rw [v₂.other _ (by decide), v₁.gpr, hdxu]
        have cx₄ : u₄.gpr .rcx = BitVec.ofNat 64 (c + 16) := by rw [v₄.gpr, g₃, cx₂]
        have x₄ : Next σ k (c + 16) (u₄.xmm .xmm0) := fun i hi => by
          rw [v₄.xmm, show XBinOp.eval .pxor (u₃.xmm .xmm0) (u₃.xmm .xmm0) = 0 from BitVec.xor_self, byte_zero]
          split
          · rw [tb_pad _ (by omega) (by rw [hX]; omega) (by omega)]
          · rfl
        have hz₄ : isa.eval .ne u₄ = some (!decide (c + 16 = 64 * nb σ - 16)) := by
          show u₄.zf.map (!·) = _
          rw [v₄.zf, z₃, cx₂, dx₂, sub_beq_zero (by omega) (by omega)]; rfl
        by_cases e : c + 16 = 64 * nb σ - 16
        · exact .inl ⟨by rw [hz₄]; simp [e], k₄', by rw [m₄']; exact c₁', by rw [m₄', ← e]; exact b₁,
            by rw [cx₄, e], by rw [← e]; exact x₄⟩
        · have e' : 64 * nb σ - 16 - 16 * (n - 1) = c + 16 := by omega
          exact .inr ⟨by rw [hz₄]; simp [e], n - 1, by omega, by omega, by omega, k₄', by rw [m₄']; exact c₁',
            by rw [m₄', e']; exact b₁, by rw [cx₄, e'], by rw [v₄.gpr, g₃, dx₂], by rw [e']; exact x₄⟩
      · have e : 64 * nb σ - 16 - 16 * ((64 * nb σ - 16 - (len σ - 32)) / 16) = len σ - 32 := by omega
        rw [e]
        exact ⟨by omega, by omega, k₀, by rw [m₀]; exact hct, by rw [m₀]; exact hbt, cx₀, dx₀, x₀⟩
    · have hF' : len σ - 32 = 64 * nb σ - 16 := Decidable.byContradiction fun h => by simp [h] at hF
      rw [← hF']
      exact ⟨k₀, by rw [m₀]; exact hct, by rw [m₀]; exact hbt, cx₀, x₀⟩
  · -- the last 16 bytes
    refine wp_bits fun u₁ v₁ x₁ => wp_xmovq fun u₂ v₂ => wp_xshift fun u₃ v₃ => wp_xbin fun u₄ v₄ => ?_
    have k₄ := keeps_xupd (keeps_xupd (keeps_xupd (keeps_upd ku v₁ (.inl rfl)).1 v₂) v₃) v₄
    have m₄ : u₄.mem = u.mem := by rw [v₄.mem, v₃.mem, v₂.mem, v₁.mem]
    refine wp_xstore (a := W σ + BitVec.ofNat 64 buf + BitVec.ofNat 64 (64 * nb σ - 16))
      (by rw [ea_ix _ _ _ (d := (buf : Int)) buf rfl, k₄.gpr _ (by decide) (by decide) (by decide), hb.r8, v₄.gpr, v₃.gpr,
        v₂.gpr, v₁.other _ (by decide), hcu, add_ofNat, add_ofNat, Nat.add_comm])
      (by rw [k₄.wr, hb.wr, add_ofNat]; exact wr_work hp rfl (by simp only [workLen]; omega)) fun u₅ v₅ => WP.block_nil ?_
    obtain ⟨k₅, c₅⟩ := keeps_store hp hsl k₄ (by rw [m₄]; exact cu) (o := 64 * nb σ - 16) (by omega) v₅
    refine ⟨k₅, c₅, ?_⟩
    have e38 : σ.gpr .rdx + BitVec.signExtend 64 (38 : BitVec 32) = BitVec.ofNat 64 (len σ + 38) := by
      apply BitVec.eq_of_toNat_eq
      rw [show BitVec.signExtend 64 (38 : BitVec 32) = BitVec.ofNat 64 38 by decide, BitVec.toNat_add,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have x : u₄.xmm .xmm0 = u.xmm .xmm0 ||| ((0 : BitVec 64) ++ bswap64 (BitVec.ofNat 64 ((len σ + 38) * 2 ^ 3))) <<< (8 * 8) := by
      rw [v₄.xmm, v₃.other _ (by decide), v₂.other _ (by decide), x₁, v₃.xmm, v₂.xmm, v₁.gpr,
        ku.gpr _ (by decide) (by decide) (by decide), hb.r14, e38, ofNat_shl _ _ (by omega)]
      rfl
    rw [v₅.mem, x, m₄]
    refine cont_mono (k := 64 * nb σ - 16 + 16) (cont_writeW128 bu (by omega) fun i hi => ?_) (by omega)
    rw [byte_or, xu i hi, byte_shl _ hi]
    by_cases c : i < 8
    · rw [ite_eq_left c, ite_eq_left (by omega), or_zero]
    · rw [ite_eq_right c, ite_eq_right (by omega), zero_or, byte_movq _ (by omega), ite_eq_left (by omega),
        bswap64_byte _ (by omega), tb_len _ (by rw [hX]; omega) (by rw [hX]; omega) (by omega), hX,
        show (len σ + 38) * 2 ^ 3 = 8 * (len σ + 38) by omega]
      congr 2; omega

/-- `build L st buf`: lane `k`'s hash value after the key's block in
`work[st]` and the blocks of `tail` of its message in `work[buf]`. -/
theorem build_ok (hp : Thash4Pre sha2Fam 16 stk σ) {s : State} (hb : Base σ stk s) {st buf : Nat}
    (hsl : Slots st buf) {L : Reg} (hL : L ≠ .rax ∧ L ≠ .rcx ∧ L ≠ .rdx) {k : Nat} (hk4 : k < 4)
    (hLk : s.gpr L = laneP σ k)
    (hl : ∀ j < len σ, s.mem (laneP σ k + BitVec.ofNat 64 j) = σ.mem (laneP σ k + BitVec.ofNat 64 j)) :
    WP isa (build L st buf) s (fun u => Keeps σ st buf s u ∧
      Cont u.mem (W σ + BitVec.ofNat 64 st) (fmid σ) 32 ∧
      Cont u.mem (W σ + BitVec.ofNat 64 buf) (tb (msg σ k)) (64 * nb σ)) :=
  WP.seq (WP.block_append (WP.mono (midCopy_ok hp hb hsl 2 (Nat.le_refl _)) fun _ ⟨kt, ct⟩ =>
    WP.mono (head_ok hp hb hsl hL hk4 hLk hl kt ct) fun _ ⟨ku, cu, bu⟩ =>
      WP.seq (WP.mono (msgCopy_ok hp hb hsl hL hk4 hLk hl ku cu bu) fun _ ⟨kv, cv, bv, hcx⟩ =>
        padding_ok hp hb hsl hL hk4 hLk hl kv cv bv hcx)))

end Build

/-! ## `out` -/

/-- The first 16 bytes of the digest of the hash value at `p`. -/
theorem digest_take16 (m : Mem) (p : Addr) :
    (Proof.Sha256.md.digest (Proof.Sha256.md.stateAt m p)).take 16 =
      (List.range 16).map fun j => (m.readW (p + BitVec.ofNat 64 (4 * (j / 4))) 32).extractLsb' (8 * (3 - j % 4)) 8 := by
  rw [Proof.Sha256.digest_eq]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, VG.Proof.MdStream.bytes32, List.append_nil]
  rfl

/-- Byte `j` of the output, from the hash value at `p`. -/
abbrev outByte (m : Mem) (p : Addr) (j : Nat) : Byte :=
  (m.readW (p + BitVec.ofNat 64 (4 * (j / 4))) 32).extractLsb' (8 * (3 - j % 4)) 8

/-- `out L st`: the first four words of `work[st]`, big-endian, to lane `k`'s output. -/
theorem out_ok (hp : Thash4Pre sha2Fam 16 stk σ) {L : Reg} (hL : L ≠ .rax) {k : Nat} (hk4 : k < 4) {st : Nat}
    (hst : st + 32 ≤ 1600) {t : State} (hLk : t.gpr L = laneP σ k) (hr8 : t.gpr .r8 = W σ) (hw : t.wr = σ.wr)
    (hr : t.rd = σ.rd) : ∀ i ≤ 4, WP isa (.block ((List.range i).flatMap fun i =>
        [.mov32 .rax (.mem (at_ .r8 (st + 4 * i))), .bswap32 .rax, .store32 (at_ L (48 + 4 * i)) .rax])) t
      (fun u => (∀ r, r ≠ .rax → u.gpr r = t.gpr r) ∧ u.rd = t.rd ∧ u.wr = t.wr ∧
        Cont u.mem (laneP σ k + BitVec.ofNat 64 48) (outByte t.mem (W σ + BitVec.ofNat 64 st)) (4 * i) ∧
        Frame [⟨laneP σ k + BitVec.ofNat 64 48, 16⟩] t.mem u.mem) := by
  have hd := dims hp
  have hW := hd.work_fit
  have hl := hd.lanes_fit
  have hs := hd.str_lo
  have h2 := kstr_le (σ := σ) hk4
  intro i
  induction i with
  | zero => intro _; exact WP.block_nil ⟨fun _ _ => rfl, rfl, rfl, cont_zero _ _ _, Frame.refl _ _⟩
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun u ⟨g, r, w, c, f⟩ => ?_)
    refine wp_mov32m (a := W σ + BitVec.ofNat 64 (st + 4 * i)) (by rw [ea_at, g _ (by decide), hr8])
      (by rw [r, w, hr, hw]; exact rw_work hp rfl (by simp only [workLen]; omega)) fun u₁ v₁ => ?_
    refine wp_bswap32 fun u₂ v₂ => ?_
    refine wp_store32 (a := laneP σ k + BitVec.ofNat 64 48 + BitVec.ofNat 64 (4 * i))
      (by rw [ea_at, v₂.other _ hL, v₁.other _ hL, g _ hL, hLk, add_ofNat (laneP σ k) 48 (4 * i)])
      (by rw [v₂.wr, v₁.wr, w, hw, add_ofNat (laneP σ k) 48 (4 * i)]
          exact wr_lane hp rfl hk4 (by omega) (by omega)) fun u₃ v₃ => ?_
    refine WP.block_nil ⟨fun r' hr' => by rw [v₃.gpr, v₂.other _ hr', v₁.other _ hr', g _ hr'],
      by rw [v₃.rd, v₂.rd, v₁.rd, r], by rw [v₃.wr, v₂.wr, v₁.wr, w], ?_, ?_⟩
    · rw [v₃.mem, v₂.gpr, v₁.gpr, v₂.mem, v₁.mem, setWidth32, setWidth32]
      refine cont_writeW32 c (by omega) (by omega) (by omega) fun j hj _ => ?_
      rw [bswap32_byte _ hj, outByte, show (4 * i + j) / 4 = i by omega, show (4 * i + j) % 4 = j by omega,
        add_ofNat (W σ) st (4 * i)]
      congr 1
      refine Mem.readW_congr fun q hq => f _ fun r hr hc => ?_
      simp only [List.mem_singleton] at hr
      subst hr
      rw [laneP_off] at hc
      refine hp.lanes_work _ ((Offset.sub_base (σ.gpr .rdi) (d := k * str σ + 48) (n := 16) (k := 4 * str σ)
        (by omega)) _ hc) ?_
      rw [add_ofNat (W σ) (st + 4 * i) q]
      exact Offset.contains_base (W σ) (d := st + 4 * i + q) (n := 1) (k := workLen) (by simp only [workLen]; omega)
        (by omega)
    · rw [v₃.mem, v₂.mem, v₁.mem]
      refine f.writeW (List.mem_singleton_self _) _ ?_
      rw [add_ofNat (laneP σ k) 48 (4 * i)]
      exact Offset.contains (laneP σ k) (d := 48 + 4 * i) (e := 48) (by omega) (by omega) (by omega)

end VG.Proof.SlhDsa.X86_64.Thash4Sha2
