module

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Contract
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Thash4
public import VerifiedGarbage.Proof.SlhDsa.Shake
public import VerifiedGarbage.Proof.Sha3.Stream
public import VerifiedGarbage.Proof.Sha3.X2Contract
public import VerifiedGarbage.Proof.Sha3.PPC64LE.X2
public import VerifiedGarbage.Proof.X25519.PPC64LE.Instr
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Blocks
import VerifiedGarbage.Proof.Sha3.PPC64LE.X2Lit
import VerifiedGarbage.Proof.Sha3.Arith
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
meta import VerifiedGarbage.Proof.Sha3.PPC64LE.X2Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit

-- separate module: it builds in parallel with the constant-time checks (`Thash4CT`).

/-!
# SLH-DSA on PPC64LE: `thash4`, correctness

`Thash4.thash4 n` from a state satisfying `Thash4Pre shakeFam n` ends with
each output `SHAKE256` of its message, the calling convention's registers
and the return address kept, and memory changed only in the outputs and
the first `workUsed` bytes of `work` (`correct`). As AArch64's proof
(`Proof/SlhDsa/AArch64/Thash4Correct.lean`), it follows the code: the
prologue (`pro_ok`), the loop that absorbs a doubleword of each message at a
time with the invariant `Inv` (`body_ok`), the padding, the last
permutation, the extraction and the restoring of the registers and of the
return address. The four states are two pairs of the two-way permutation
(`St4`, lane `i` of state `k` at `la p i k`), which `call_x2` permutes.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Thash4

open VG VG.PPC64LE
open VG.Impl.SlhDsa.PPC64LE.Thash4
open VG.Proof.Sha3 (byteOf xorAt xorByte Rep rep_nil rep_append byteOf_xorAt byteOf_xorByte getElem!_eq stateX2At)
open VG.Proof.X25519.PPC64LE (Upd Mupd wp_add wp_xor wp_li wp_addi wp_subi wp_lsl eval_zero eval_nonzero)
open VG.Proof.SlhDsa.PPC64LE.Blocks (wp_ld wp_std wp_mov)
open VG.Spec.Sha3 (bytesAt keccakF)
open VG.Proof.SlhDsa (finalState)
open VG.Proof.SlhDsa.PPC64LE (Thash4Pre msg outAt thash4Changes workUsed)

abbrev KState := Spec.Sha3.State

/-! ## Memory, byte by byte -/

theorem addOf (p : Addr) (a b : Nat) : p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Byte `j < 8` of the doubleword at `a`. -/
theorem byte_readW (m : Mem) (a : Addr) {j : Nat} (hj : j < 8) :
    m (a + BitVec.ofNat 64 j) = (m.readW a 64).extractLsb' (8 * j) 8 := by
  rw [← Mem.extractLsb'_read m a (n := 8) hj]
  simp only [Mem.readW]
  rfl

/-- Byte `j < 8` of a doubleword written. -/
theorem writeW_in (m : Mem) (a : Addr) (v : BitVec 64) {j : Nat} (hj : j < 8) :
    (m.writeW a v) (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
  rw [byte_readW (m.writeW a v) a hj, Mem.readW_writeW_self64]

/-- A byte outside a doubleword written. -/
theorem writeW_out (m : Mem) (a : Addr) (v : BitVec 64) {x : Addr} (h : 8 ≤ (x - a).toNat) :
    (m.writeW a v) x = m x :=
  Mem.write_apply (n := 8) (by omega_using [h])

/-- Two lanes with the same bytes. -/
theorem lane_ext {v w : BitVec 64} (h : ∀ j < 8, v.extractLsb' (8 * j) 8 = w.extractLsb' (8 * j) 8) :
    v = w := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have := congrArg (·.getLsbD (b % 8)) (h (b / 8) (by omega_using [hb]))
  simp only [BitVec.getLsbD_extractLsb', show b % 8 < 8 by omega_using [], decide_true, Bool.true_and] at this
  rwa [show 8 * (b / 8) + b % 8 = b by omega_using []] at this

theorem readW_frame {m m' : Mem} {rs : List Region} (hf : Frame rs m m') {a : Addr}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨a, 8⟩ r) : m'.readW a 64 = m.readW a 64 :=
  hf.readW (r := ⟨a, 8⟩) (by simp [Region.Contains]) hd (by decide)

/-! ## Steps -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `mflr d`. -/
theorem wp_mflr {d : Reg} (k : ∀ s', Upd s s' d s.lr → WP isa (.block is) s' Q) :
    WP isa (.block (.mflr d :: is)) s Q :=
  VG.Proof.X25519.PPC64LE.WP.cons exec_mflr (k _ (Upd.write _ _ _))

/-- `mtlr r`. -/
theorem wp_mtlr {r : Reg}
    (k : ∀ s', s'.gpr = s.gpr → s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp →
      s'.lr = s.gpr r → WP isa (.block is) s' Q) :
    WP isa (.block (.mtlr r :: is)) s Q :=
  VG.Proof.X25519.PPC64LE.WP.cons exec_mtlr (k _ rfl rfl rfl rfl rfl rfl)

/-- `ld t, off(n)`, which keeps the link register. -/
theorem wp_ldL {t n : Reg} {off : Nat} {a : Addr} (hn : n ≠ .r0) (ho : off < 2 ^ 15 ∧ off % 4 = 0)
    (ha : s.gpr n + BitVec.ofNat 64 off = a) (hin : InRegions (s.rd ++ s.wr) a 8)
    (k : ∀ s', Upd s s' t (s.mem.readW a 64) → s'.lr = s.lr → WP isa (.block is) s' Q) :
    WP isa (.block (.load .d t n off :: is)) s Q := by
  subst ha
  exact VG.Proof.X25519.PPC64LE.WP.cons (exec_load_d hn ho hin) (k _ (Upd.write _ _ _) rfl)

theorem wp_nil (h : Q s) : WP isa (.block []) s Q := WP.of_runBlock ⟨s, runBlock_nil, h⟩

end

/-! ## The four states

States `2q` and `2q + 1` are the pair at `p + 400 q`: lane `i` of state `k`
is the doubleword at `la p i k`. -/

/-- The offset of lane `i` of state `k`. -/
abbrev lo (i k : Nat) : Nat := 400 * (k / 2) + 16 * i + 8 * (k % 2)

/-- Lane `i` of state `k` of the four at `p`. -/
abbrev la (p : Addr) (i k : Nat) : Addr := p + BitVec.ofNat 64 (lo i k)

/-- Byte `q` of state `k` of the four at `p`. -/
abbrev ba (p : Addr) (k q : Nat) : Addr := p + BitVec.ofNat 64 (lo (q / 8) k + q % 8)

/-- The four states at `p`. -/
def St4 (m : Mem) (p : Addr) (A : Nat → KState) : Prop :=
  ∀ i < 25, ∀ k < 4, m.readW (la p i k) 64 = (A k)[i]!

theorem lo_lt {i k : Nat} (hi : i < 25) (hk : k < 4) : lo i k + 8 ≤ 800 := by
  simp only [lo]; omega_using [hi, hk]

theorem la_byte (p : Addr) {i k j : Nat} (hj : j < 8) :
    la p i k + BitVec.ofNat 64 j = ba p k (8 * i + j) := by
  rw [la, addOf, ba, show (8 * i + j) / 8 = i by omega_using [hj], show (8 * i + j) % 8 = j by omega_using [hj]]

theorem st4_of_bytes {m : Mem} {p : Addr} {A : Nat → KState}
    (h : ∀ k < 4, ∀ q < 200, m (ba p k q) = byteOf (A k) q) : St4 m p A := fun i hi k hk =>
  lane_ext fun j hj => by
    rw [← byte_readW _ _ hj, la_byte _ hj, h k hk _ (by omega_using [hi, hj]),
      Proof.Sha3.byteOf_eq _ hi hj, getElem!_eq _ hi]

theorem byte_of_st4 {m : Mem} {p : Addr} {A : Nat → KState} (h : St4 m p A) {k q : Nat} (hk : k < 4)
    (hq : q < 200) : m (ba p k q) = byteOf (A k) q := by
  rw [byteOf, ← h (q / 8) (by omega_using [hq]) k hk, ← byte_readW _ _ (by omega_using []),
    la_byte _ (by omega_using []), show 8 * (q / 8) + q % 8 = q by omega_using []]

theorem ba_lt {k q : Nat} (hk : k < 4) (hq : q < 200) : lo (q / 8) k + q % 8 < 800 := by
  have := lo_lt (i := q / 8) (by omega_using [hq]) hk
  omega_using [this]

theorem st4_congr {m : Mem} {p : Addr} {A B : Nat → KState} (h : St4 m p A) (e : ∀ k < 4, A k = B k) :
    St4 m p B := fun i hi k hk => by rw [← e k hk]; exact h i hi k hk

/-- Memory that frames `rs` keeps the four states at `p` if none of `rs`
meets them. -/
theorem st4_frame {m m' : Mem} {p : Addr} {A : Nat → KState} (h : St4 m p A) {rs : List Region}
    (hf : Frame rs m m') (hd : ∀ r ∈ rs, Region.Disjoint ⟨p, 800⟩ r) : St4 m' p A := fun i hi k hk => by
  rw [← h i hi k hk]
  exact readW_frame hf fun r hr => (hd r hr).sub_left (Offset.sub_base p (lo_lt hi hk))

/-- Writing lane `i` of state `k`, its bytes those of the lane XORed with
`bs`. -/
theorem st4_xorLane {m : Mem} {p : Addr} {A : Nat → KState} (h : St4 m p A) {i k : Nat}
    (hi : i < 25) (hk : k < 4) {v : BitVec 64} {bs : List Byte} (hbs : bs.length = 8)
    (hv : ∀ d < 8, v.extractLsb' (8 * d) 8 = m (la p i k + BitVec.ofNat 64 d) ^^^ bs.getD d 0) :
    St4 (m.writeW (la p i k) v) p (fun k' => if k' = k then xorAt (A k') (8 * i) bs else A k') := by
  refine st4_of_bytes fun k' hk' q hq => ?_
  by_cases c : k' = k ∧ q / 8 = i
  · obtain ⟨rfl, hqi⟩ := c
    have e : ba p k' q = la p i k' + BitVec.ofNat 64 (q % 8) := by
      rw [la_byte _ (by omega_using []), ← hqi, show 8 * (q / 8) + q % 8 = q by omega_using []]
    rw [e, writeW_in _ _ _ (by omega_using []), hv _ (by omega_using []), la_byte _ (by omega_using []),
      ← hqi, show 8 * (q / 8) + q % 8 = q by omega_using [], byte_of_st4 h hk hq, ite_eq_left rfl,
      byteOf_xorAt _ _ _ hq, hbs, ite_eq_left (by omega_using [hqi]), show q - 8 * (q / 8) = q % 8 by omega_using []]
  · have hne : 8 ≤ (ba p k' q - la p i k).toNat := by
      have h1 := ba_lt hk' hq
      have h2 := lo_lt hi hk
      simp only [ba, la, lo] at h1 h2 ⊢
      rw [Offset.sub_toNat' _ (by omega_using [h1, h2, hk, hk', hq, hi]) (by omega_using [h1, h2, hk, hk', hq, hi])]
      split <;> rename_i hs <;> omega_using [c, hi, hk, hk', hq, hs]
    rw [writeW_out _ _ _ hne, byte_of_st4 h hk' hq]
    by_cases e : k' = k
    · subst e
      rw [ite_eq_left rfl, byteOf_xorAt _ _ _ hq, hbs, ite_eq_right (by omega_using [c])]
    · rw [ite_eq_right e]

/-- Pair `q` of the four states, as the two-way permutation reads it. -/
theorem st4_x2 {m : Mem} {p : Addr} {A : Nat → KState} (h : St4 m p A) {q j : Nat} (hq : q < 2) (hj : j < 2) :
    stateX2At m (p + BitVec.ofNat 64 (400 * q)) j = A (2 * q + j) := by
  apply Vector.ext; intro i hi
  rw [← getElem!_eq _ hi, ← getElem!_eq _ hi, Proof.Sha3.PPC64LE.X2.stateX2_get _ _ hi, addOf,
    ← h i hi (2 * q + j) (by omega_using [hq, hj])]
  exact congrArg (fun x => m.readW (p + BitVec.ofNat 64 x) 64) (by unfold lo; omega_using [hq, hj])

theorem st4_of_x2 {m : Mem} {p : Addr} {A : Nat → KState}
    (h : ∀ q < 2, ∀ j < 2, stateX2At m (p + BitVec.ofNat 64 (400 * q)) j = A (2 * q + j)) : St4 m p A := by
  intro i hi k hk
  have e := h (k / 2) (by omega_using [hk]) (k % 2) (by omega_using [])
  rw [show 2 * (k / 2) + k % 2 = k by omega_using []] at e
  rw [← e, Proof.Sha3.PPC64LE.X2.stateX2_get _ _ hi, addOf]
  exact congrArg (fun x => m.readW (p + BitVec.ofNat 64 x) 64) (by unfold lo; omega_using [])

/-! ## The two-way permutation -/

theorem x2_noFrames : Impl.Sha3.PPC64LE.X2.code.noFrames = true := by lit_decide

/-- A call of the two-way permutation on the pair at `p`, with its working
space at `q`. -/
theorem call_x2 {s : State} {p q : Addr} (h3 : s.gpr .r3 = p) (h4 : s.gpr .r4 = q)
    (hd : (Proof.Sha3.PPC64LE.X2.pairR p).Disjoint (Proof.Sha3.PPC64LE.X2.scrR q))
    (hc : Covers [Proof.Sha3.PPC64LE.X2.pairR p, Proof.Sha3.PPC64LE.X2.scrR q] s.wr) {Q : State → Prop}
    (k : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp →
      Frame [Proof.Sha3.PPC64LE.X2.pairR p, Proof.Sha3.PPC64LE.X2.scrR q] s.mem s'.mem →
      (∀ r ∈ preserved, s'.gpr r = s.gpr r) →
      (∀ j < 2, stateX2At s'.mem p j = keccakF (stateX2At s.mem p j)) → Q s') :
    WP isa (.call Impl.Sha3.PPC64LE.X2.name Impl.Sha3.PPC64LE.X2.code) s Q := by
  have c3 : ∀ rd wr, (s.callEntry.withRegions rd wr).gpr .r3 = p := fun rd wr => by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), h3]
  have c4 : ∀ rd wr, (s.callEntry.withRegions rd wr).gpr .r4 = q := fun rd wr => by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), h4]
  refine WP.call (k := Proof.Sha3.PPC64LE.X2.x2K) Proof.Sha3.PPC64LE.X2.code_ok (rd := [])
    (wr := [Proof.Sha3.PPC64LE.X2.pairR p, Proof.Sha3.PPC64LE.X2.scrR q]) ⟨rfl, ?_, ?_⟩ (Covers.right hc) hc
    (fun s' hr hw hsp hf hpres _ hpost => k s' hr hw hsp hf hpres ?_) x2_noFrames
  · show _ = [Proof.Sha3.PPC64LE.X2.pairR _, Proof.Sha3.PPC64LE.X2.scrR _]
    rw [c3, c4]; rfl
  · rw [c3, c4]; exact hd
  · obtain ⟨p0, p1⟩ := hpost
    rw [c3] at p0 p1
    intro j hj
    rcases (show j = 0 ∨ j = 1 by omega_using [hj]) with rfl | rfl
    · exact p0
    · exact p1

end VG.Proof.SlhDsa.PPC64LE.Thash4
