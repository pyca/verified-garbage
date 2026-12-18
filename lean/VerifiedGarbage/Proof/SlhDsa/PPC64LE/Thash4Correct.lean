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

/-! ## The entry state -/

section
variable (σ : State)

abbrev inp : Addr := σ.gpr .r3
abbrev str : Nat := (σ.gpr .r4).toNat
abbrev L : Nat := (σ.gpr .r5).toNat
abbrev W : Addr := σ.gpr .r7
abbrev laneP (k : Nat) : Addr := inp σ + BitVec.ofNat 64 (k * str σ)
abbrev lanesR : Region := ⟨inp σ, 4 * str σ⟩
/-- What the code may change, from the entry state, but the outputs: the
work it uses. -/
abbrev wk : List Region := [⟨W σ, workUsed⟩]
/-- The number of doublewords of each message. -/
abbrev nw : Nat := L σ / 8

end

variable {n : Nat} {σ : State}

theorem work_fit' (hp : Thash4Pre shakeFam n σ) : (W σ).toNat + 1024 ≤ 2 ^ 64 := hp.work_fit

theorem wr_work (hp : Thash4Pre shakeFam n σ) {s : State} (hw : s.wr = σ.wr) {d k : Nat} (h : d + k ≤ 1024) :
    InRegions s.wr (W σ + BitVec.ofNat 64 d) k :=
  ⟨⟨W σ, 1024⟩, by rw [hw, hp.wr]; simp [VG.Proof.SlhDsa.PPC64LE.workLen],
    Offset.contains_base _ h (by omega_using [h])⟩

theorem rw_work (hp : Thash4Pre shakeFam n σ) {s : State} (hw : s.wr = σ.wr) {d k : Nat} (h : d + k ≤ 1024) :
    InRegions (s.rd ++ s.wr) (W σ + BitVec.ofNat 64 d) k :=
  let ⟨r, hr, hc⟩ := wr_work hp hw h; ⟨r, List.mem_append_right _ hr, hc⟩

theorem str_lt (hp : Thash4Pre shakeFam n σ) : 4 * str σ ≤ 2 ^ 64 := by
  have h1 := hp.lanes_fit
  show 4 * (σ.gpr .r4).toNat ≤ 2 ^ 64
  omega_using [h1]

theorem kstr_le {k : Nat} (hk : k < 4) : k * str σ + str σ ≤ 4 * str σ := by
  have := Nat.mul_le_mul_right (str σ) (show k + 1 ≤ 4 by omega_using [hk])
  rw [Nat.succ_mul] at this; exact this

theorem laneP_off (k d : Nat) : laneP σ k + BitVec.ofNat 64 d = inp σ + BitVec.ofNat 64 (k * str σ + d) :=
  addOf _ _ _

theorem laneP_zero : laneP σ 0 = σ.gpr .r3 := by simp [laneP, inp]

theorem laneP_succ (k : Nat) : laneP σ (k + 1) = laneP σ k + σ.gpr .r4 := by
  simp only [laneP, inp, str]
  rw [Nat.succ_mul, ← addOf, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem rd_lane (hp : Thash4Pre shakeFam n σ) {s : State} (hw : s.wr = σ.wr) {k d : Nat} (hk : k < 4)
    (hd : d + 8 ≤ str σ) : InRegions (s.rd ++ s.wr) (laneP σ k + BitVec.ofNat 64 d) 8 := by
  have := str_lt hp
  refine ⟨lanesR σ, List.mem_append_right _ (by rw [hw, hp.wr]; simp), ?_⟩
  have h2 := kstr_le (σ := σ) hk
  rw [laneP_off]
  exact Offset.contains_base _ (by omega_using [hd, h2]) (by omega_using [hd, h2, this])

theorem wr_lane (hp : Thash4Pre shakeFam n σ) {s : State} (hw : s.wr = σ.wr) {k d : Nat} (hk : k < 4)
    (hd : d + 8 ≤ str σ) : InRegions s.wr (laneP σ k + BitVec.ofNat 64 d) 8 := by
  have := str_lt hp
  refine ⟨lanesR σ, by rw [hw, hp.wr]; simp, ?_⟩
  have h2 := kstr_le (σ := σ) hk
  rw [laneP_off]
  exact Offset.contains_base _ (by omega_using [hd, h2]) (by omega_using [hd, h2, this])

/-- A byte of the lanes, framed by the work. -/
theorem lane_byte {m : Mem} (hp : Thash4Pre shakeFam n σ) (hf : Frame (wk σ) σ.mem m) {a : Addr}
    (ha : (lanesR σ).Contains a 1) : m a = σ.mem a :=
  hf a fun r hr hc => by
    rw [List.mem_singleton] at hr; subst hr
    exact hp.lanes_work a ha (Region.sub_prefix (by decide) a hc)

theorem msg_byte (k : Nat) {j : Nat} (hj : j < L σ) :
    (msg σ k).getD j 0 = σ.mem (laneP σ k + BitVec.ofNat 64 j) := by
  simp [msg, bytesAt, hj]

theorem length_msg (k : Nat) : (msg σ k).length = L σ := by simp [msg, bytesAt]

theorem len_eq (hp : Thash4Pre shakeFam n σ) : L σ = 8 * nw σ := by
  have h := hp.len_mod
  show (σ.gpr .r5).toNat = 8 * ((σ.gpr .r5).toNat / 8)
  omega_using [h]

/-! ## The invariant of the loop -/

/-- The callee-saved registers the code does not use. -/
def kept : List Reg := [.r2, .r14, .r15, .r16, .r17, .r18, .r19, .r20, .r30, .r31]

theorem kept_ne {r d : Reg} (hr : r ∈ kept) (hd : d ∉ kept) : r ≠ d := fun e => hd (e ▸ hr)

theorem kept_pres : ∀ r ∈ kept, r ∈ preserved := by decide

/-- After `w` doublewords of each message. -/
structure Inv (σ : State) (w : Nat) (s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  wreg : s.gpr .r21 = W σ
  ptr : ∀ k < 4, s.gpr (lanePtr k) = laneP σ k
  pos : s.gpr .r26 = BitVec.ofNat 64 (8 * w)
  left : s.gpr .r27 = BitVec.ofNat 64 (L σ - 8 * w)
  row : s.gpr .r28 = W σ + BitVec.ofNat 64 (16 * (w % 17))
  cnt : s.gpr .r29 = BitVec.ofNat 64 (17 - w % 17)
  st : St4 s.mem (W σ) (fun k => Rep 136 ((msg σ k).take (8 * w)))
  frame : Frame (wk σ) σ.mem s.mem
  sv : ∀ p ∈ saved, s.mem.readW (W σ + BitVec.ofNat 64 p.2) 64 = σ.gpr p.1
  slr : s.mem.readW (W σ + BitVec.ofNat 64 oLr) 64 = σ.lr
  keep : ∀ r ∈ kept, s.gpr r = σ.gpr r

/-! ## The prologue -/

/-- The saved register `i`. -/
def sreg (i : Nat) : Reg := [Reg.r21, .r22, .r23, .r24, .r25, .r26, .r27, .r28, .r29].getD i .r21

theorem saved_eq : saved = (List.range 9).map fun i => (sreg i, oSave + 8 * i) := rfl

theorem sreg_ne0 : ∀ i < 9, sreg i ≠ .r0 := by decide

theorem saves_ok (hp : Thash4Pre shakeFam n σ) : ∀ j ≤ 9, ∀ t : State, t.gpr .r7 = W σ → t.wr = σ.wr →
    WP isa (.block ((List.range j).map fun i => .store .d (sreg i) .r7 (oSave + 8 * i))) t (fun t' =>
      t'.gpr = t.gpr ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧ t'.sp = t.sp ∧
      (∀ i < j, t'.mem.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i)) 64 = t.gpr (sreg i)) ∧
      Frame [⟨W σ + BitVec.ofNat 64 oSave, 72⟩] t.mem t'.mem) := by
  have hW := work_fit' hp
  intro j
  induction j with
  | zero => intro _ t _ _; exact wp_nil ⟨rfl, rfl, rfl, rfl, fun i hi => absurd hi (by omega_using []), Frame.refl _ _⟩
  | succ j ih =>
    intro hj t h7 hw
    rw [List.range_succ, List.map_append]
    refine WP.block_append (WP.mono (ih (by omega_using [hj]) t h7 hw) fun t₁ ⟨g₁, r₁, w₁, p₁, b₁, f₁⟩ => ?_)
    refine wp_std (a := W σ + BitVec.ofNat 64 (oSave + 8 * j)) (by decide)
      ⟨by simp only [oSave]; omega_using [hj], by simp only [oSave]; omega_using []⟩
      (by rw [g₁, h7]) (wr_work hp (by rw [w₁, hw]) (by simp only [oSave]; omega_using [hj])) fun t₂ m₂ => wp_nil ?_
    refine ⟨by rw [m₂.gpr, g₁], by rw [m₂.rd, r₁], by rw [m₂.wr, w₁], by rw [m₂.sp, p₁], fun i hi => ?_, ?_⟩
    · rw [m₂.mem, g₁]
      by_cases c : i < j
      · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega_using [c]) (by simp only [oSave]; omega_using [hj, hW, c])
          (by simp only [oSave]; omega_using [hj, hW, c])) (by decide), b₁ i c]
      · obtain rfl : i = j := by omega_using [hi, c]
        rw [Mem.readW_writeW_self64]
    · rw [m₂.mem]
      exact f₁.writeW (List.mem_singleton_self _) _ (Offset.contains _ (by simp only [oSave]; omega_using [])
        (by simp only [oSave]; omega_using [hj]) (by simp only [oSave]; omega_using [hW]))

theorem byteOf_zero (q : Nat) : byteOf Spec.Sha3.zero q = 0 := by
  have : (Spec.Sha3.zero)[q / 8]! = 0 := by
    by_cases h : q / 8 < 25
    · rw [getElem!_pos Spec.Sha3.zero (q / 8) h]; simp [Spec.Sha3.zero]
    · rw [getElem!_neg Spec.Sha3.zero (q / 8) h]; rfl
  rw [byteOf, this]; simp

/-- The states zeroed. -/
theorem zeros_ok (hp : Thash4Pre shakeFam n σ) : ∀ j ≤ 100, ∀ t : State, t.gpr .r21 = W σ → t.wr = σ.wr →
    t.gpr .r9 = 0 →
    WP isa (.block ((List.range j).map fun i => .store .d .r9 .r21 (8 * i))) t (fun t' => t'.gpr = t.gpr ∧
      t'.rd = t.rd ∧ t'.wr = t.wr ∧ t'.sp = t.sp ∧
      (∀ q < 8 * j, t'.mem (W σ + BitVec.ofNat 64 q) = 0) ∧ Frame [⟨W σ, 800⟩] t.mem t'.mem) := by
  have hW := work_fit' hp
  intro j
  induction j with
  | zero => intro _ t _ _ _; exact wp_nil ⟨rfl, rfl, rfl, rfl, fun q hq => absurd hq (by omega_using []), Frame.refl _ _⟩
  | succ j ih =>
    intro hj t h21 hw h0
    rw [List.range_succ, List.map_append]
    refine WP.block_append (WP.mono (ih (by omega_using [hj]) t h21 hw h0) fun t₁ ⟨g₁, r₁, w₁, p₁, b₁, f₁⟩ => ?_)
    refine wp_std (a := W σ + BitVec.ofNat 64 (8 * j)) (by decide) ⟨by omega_using [hj], by omega_using []⟩
      (by rw [g₁, h21]) (wr_work hp (by rw [w₁, hw]) (by omega_using [hj])) fun t₂ m₂ => wp_nil ?_
    refine ⟨by rw [m₂.gpr, g₁], by rw [m₂.rd, r₁], by rw [m₂.wr, w₁], by rw [m₂.sp, p₁], fun q hq => ?_, ?_⟩
    · rw [m₂.mem, g₁, h0]
      by_cases c : q < 8 * j
      · have e := Offset.sub_toNat' (W σ) (d := 8 * j) (e := q) (by omega_using [hj]) (by omega_using [hq, hj])
        rw [writeW_out _ _ _ (by rw [e]; split <;> rename_i hs <;> omega_using [c, hs, hq, hj]), b₁ q c]
      · rw [show W σ + BitVec.ofNat 64 q = W σ + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 (q - 8 * j) by
          rw [addOf, show 8 * j + (q - 8 * j) = q by omega_using [c]], writeW_in _ _ _ (by omega_using [c, hq])]
        simp
    · rw [m₂.mem]
      exact f₁.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj]))

theorem mem_saved {p : Reg × Nat} (h : p ∈ saved) : ∃ i < 9, p = (sreg i, oSave + 8 * i) := by
  rw [saved_eq, List.mem_map] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, List.mem_range.mp hi, rfl⟩

theorem save_eq : save = ([.mflr .r0, .store .d .r0 .r7 oLr] : List Instr) ++
    (List.range 9).map (fun i => .store .d (sreg i) .r7 (oSave + 8 * i)) := rfl

theorem pro_eq : pro = save ++ (([mov .r21 .r7, mov .r22 .r3, .add .r23 .r22 .r4, .add .r24 .r23 .r4,
    .add .r25 .r24 .r4, .li .r26 0, mov .r27 .r5, mov .r28 .r21, .li .r29 17] : List Instr) ++
    (.li .r9 0 :: (List.range 100).map fun i => .store .d .r9 .r21 (8 * i))) := by
  simp only [pro, zero, List.append_assoc]

theorem pro_ok (hp : Thash4Pre shakeFam n σ) : WP isa (.block pro) σ (Inv σ 0) := by
  have hW := work_fit' hp
  rw [pro_eq, save_eq, List.append_assoc]
  refine WP.block_append ?_
  refine wp_mflr fun s₁ u₁ => wp_std (a := W σ + BitVec.ofNat 64 oLr) (by decide) (by decide)
    (by rw [u₁.other _ (by decide)]) (by rw [u₁.wr]; exact wr_work hp rfl (by decide)) fun s₂ m₂ => wp_nil ?_
  have e2 : ∀ r, r ≠ .r0 → s₂.gpr r = σ.gpr r := fun r h => by rw [m₂.gpr, u₁.other _ h]
  have mem₂ : s₂.mem = σ.mem.writeW (W σ + BitVec.ofNat 64 oLr) σ.lr := by rw [m₂.mem, u₁.gpr, u₁.mem]
  rw [WP.block_append_iff]
  refine WP.mono (saves_ok hp 9 (Nat.le_refl _) s₂ (e2 _ (by decide)) (by rw [m₂.wr, u₁.wr]))
    fun s₃ ⟨g₃, r₃, w₃, p₃, b₃, f₃⟩ => ?_
  have e3 : ∀ r, r ≠ .r0 → s₃.gpr r = σ.gpr r := fun r h => by rw [g₃, e2 _ h]
  rw [WP.block_append_iff]
  refine wp_mov (by decide) fun s₄ u₄ => ?_
  have a21 : s₄.gpr .r21 = W σ := by rw [u₄.gpr, e3 _ (by decide)]
  refine wp_mov (by decide) fun s₅ u₅ => ?_
  have a22 : s₅.gpr .r22 = laneP σ 0 := by rw [u₅.gpr, u₄.other _ (by decide), e3 _ (by decide), laneP_zero]
  refine wp_add fun s₆ u₆ => ?_
  have a23 : s₆.gpr .r23 = laneP σ 1 := by
    rw [u₆.gpr, a22, u₅.other _ (by decide), u₄.other _ (by decide), e3 _ (by decide), laneP_succ (σ := σ) 0]
  refine wp_add fun s₇ u₇ => ?_
  have a24 : s₇.gpr .r24 = laneP σ 2 := by
    rw [u₇.gpr, a23, u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), e3 _ (by decide),
      laneP_succ (σ := σ) 1]
  refine wp_add fun s₈ u₈ => ?_
  have a25 : s₈.gpr .r25 = laneP σ 3 := by
    rw [u₈.gpr, a24, u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide),
      u₄.other _ (by decide), e3 _ (by decide), laneP_succ (σ := σ) 2]
  refine wp_li (by decide) fun s₉ u₉ => wp_mov (by decide) fun s₁₀ u₁₀ => wp_mov (by decide) fun s₁₁ u₁₁ =>
    wp_li (by decide) fun s₁₂ u₁₂ => wp_nil ?_
  have k9 : ∀ r, r ≠ .r26 → r ≠ .r27 → r ≠ .r28 → r ≠ .r29 → s₁₂.gpr r = s₈.gpr r := fun r h26 h27 h28 h29 => by
    rw [u₁₂.other _ h29, u₁₁.other _ h28, u₁₀.other _ h27, u₉.other _ h26]
  have k3 : ∀ r, r ≠ .r21 → r ≠ .r22 → r ≠ .r23 → r ≠ .r24 → r ≠ .r25 → s₈.gpr r = s₃.gpr r :=
    fun r h21 h22 h23 h24 h25 => by
      rw [u₈.other _ h25, u₇.other _ h24, u₆.other _ h23, u₅.other _ h22, u₄.other _ h21]
  have m₁₂ : s₁₂.mem = s₃.mem := by
    rw [u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem]
  have rd₁₂ : s₁₂.rd = σ.rd := by
    rw [u₁₂.rd, u₁₁.rd, u₁₀.rd, u₉.rd, u₈.rd, u₇.rd, u₆.rd, u₅.rd, u₄.rd, r₃, m₂.rd, u₁.rd]
  have wr₁₂ : s₁₂.wr = σ.wr := by
    rw [u₁₂.wr, u₁₁.wr, u₁₀.wr, u₉.wr, u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, w₃, m₂.wr, u₁.wr]
  have sp₁₂ : s₁₂.sp = σ.sp := by
    rw [u₁₂.sp, u₁₁.sp, u₁₀.sp, u₉.sp, u₈.sp, u₇.sp, u₆.sp, u₅.sp, u₄.sp, p₃, m₂.sp, u₁.sp]
  have x21 : s₁₂.gpr .r21 = W σ := by
    rw [k9 _ (by decide) (by decide) (by decide) (by decide), u₈.other _ (by decide), u₇.other _ (by decide),
      u₆.other _ (by decide), u₅.other _ (by decide), a21]
  refine wp_li (by decide) fun s₁₃ u₁₃ => ?_
  refine WP.mono (zeros_ok hp 100 (Nat.le_refl _) s₁₃ (by rw [u₁₃.other _ (by decide), x21])
    (by rw [u₁₃.wr, wr₁₂]) u₁₃.gpr) fun t ⟨gt, rt, wt, pt, bt, ft⟩ => ?_
  have gT : ∀ r, r ≠ .r9 → t.gpr r = s₁₂.gpr r := fun r h => by rw [gt, u₁₃.other _ h]
  have fz : Frame [⟨W σ, 800⟩] s₃.mem t.mem := by rw [← m₁₂, ← u₁₃.mem]; exact ft
  have d8 : ∀ {d : Nat}, 800 ≤ d → d + 8 ≤ 1024 → ∀ r ∈ [(⟨W σ, 800⟩ : Region)],
      Region.Disjoint ⟨W σ + BitVec.ofNat 64 d, 8⟩ r := fun h1 h2 r hr => by
    rw [List.mem_singleton] at hr; subst hr
    exact Offset.disjoint_base _ h1 (by omega_using [h2, hW])
  refine ⟨by rw [rt, u₁₃.rd, rd₁₂], by rw [wt, u₁₃.wr, wr₁₂], by rw [pt, u₁₃.sp, sp₁₂],
    by rw [gT _ (by decide), x21], fun k hk => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun p hp' => ?_, ?_, fun r hr => ?_⟩
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega_using [hk]) with rfl | rfl | rfl | rfl
    · show t.gpr .r22 = _; rw [gT _ (by decide), k9 _ (by decide) (by decide) (by decide) (by decide),
        u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), a22]
    · show t.gpr .r23 = _; rw [gT _ (by decide), k9 _ (by decide) (by decide) (by decide) (by decide),
        u₈.other _ (by decide), u₇.other _ (by decide), a23]
    · show t.gpr .r24 = _; rw [gT _ (by decide), k9 _ (by decide) (by decide) (by decide) (by decide),
        u₈.other _ (by decide), a24]
    · show t.gpr .r25 = _; rw [gT _ (by decide), k9 _ (by decide) (by decide) (by decide) (by decide), a25]
  · rw [gT _ (by decide), u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.gpr]
  · rw [gT _ (by decide), u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.gpr, u₉.other _ (by decide),
      k3 _ (by decide) (by decide) (by decide) (by decide) (by decide), e3 _ (by decide)]
    simp
  · rw [gT _ (by decide), u₁₂.other _ (by decide), u₁₁.gpr, u₁₀.other _ (by decide), u₉.other _ (by decide),
      u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), a21]
    simp
  · rw [gT _ (by decide), u₁₂.gpr]
  · refine st4_of_bytes fun k hk q hq => ?_
    rw [bt _ (by have := ba_lt hk hq; omega_using [this])]
    simp [rep_nil, byteOf_zero]
  · refine Frame.trans (m₂ := s₂.mem) ?_ (Frame.trans (m₂ := s₃.mem) ?_ ?_)
    · rw [mem₂]
      exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _
        (Offset.contains_base _ (by decide) (by decide))
    · exact f₃.sub fun r hr => by
        rw [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (by decide)⟩
    · exact fz.sub fun r hr => by
        rw [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by decide)⟩
  · obtain ⟨i, hi, rfl⟩ := mem_saved hp'
    rw [readW_frame fz (d8 (by simp only [oSave]; omega_using []) (by simp only [oSave]; omega_using [hi])),
      b₃ i hi, e2 _ (sreg_ne0 i hi)]
  · rw [readW_frame fz (d8 (by decide) (by decide)), readW_frame f₃ fun r hr => by
        rw [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint _ (.inr (by decide)) (by decide) (by decide),
      mem₂, Mem.readW_writeW_self64]
  · rw [gT _ (kept_ne hr (by decide)), k9 _ (kept_ne hr (by decide)) (kept_ne hr (by decide))
      (kept_ne hr (by decide)) (kept_ne hr (by decide)), k3 _ (kept_ne hr (by decide)) (kept_ne hr (by decide))
      (kept_ne hr (by decide)) (kept_ne hr (by decide)) (kept_ne hr (by decide)), e3 _ (kept_ne hr (by decide))]

/-! ## A row -/

/-- The 8 bytes of message `k` after its first `8 w`. -/
abbrev chunk8 (σ : State) (k w : Nat) : List Byte := ((msg σ k).drop (8 * w)).take 8

theorem chunk8_getD (k w : Nat) {d : Nat} (hd : d < 8) :
    (chunk8 σ k w).getD d 0 = (msg σ k).getD (8 * w + d) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop, hd]

theorem length_chunk8 (k : Nat) {w : Nat} (hw : 8 * w + 8 ≤ L σ) : (chunk8 σ k w).length = 8 := by
  simp [length_msg]; omega_using [hw]

/-- Doubleword `w` of message `k`, as it is in memory framed by the work. -/
theorem msg_word (hp : Thash4Pre shakeFam n σ) {m : Mem} (hf : Frame (wk σ) σ.mem m) {k w : Nat} (hk : k < 4)
    (hw8 : 8 * w + 8 ≤ L σ) {d : Nat} (hd : d < 8) :
    (m.readW (laneP σ k + BitVec.ofNat 64 (8 * w)) 64).extractLsb' (8 * d) 8 = (chunk8 σ k w).getD d 0 := by
  have hle : L σ ≤ str σ := hp.len_le
  have h2 := kstr_le (σ := σ) hk
  have := str_lt hp
  rw [← byte_readW _ _ hd, addOf, chunk8_getD _ _ hd, msg_byte _ (by omega_using [hd, hw8])]
  refine lane_byte hp hf ?_
  rw [laneP_off]
  exact Offset.contains_base _ (by omega_using [hd, hw8, hle, h2]) (by omega_using [hd, hw8, hle, h2, this])

/-- Lane `r` of state `k` XORed with doubleword `w` of message `k`. -/
theorem xorWord (hp : Thash4Pre shakeFam n σ) {m m' : Mem} (hf : Frame (wk σ) σ.mem m') {A : Nat → KState}
    (h : St4 m (W σ) A) {r k w : Nat} (hr : r < 25) (hk : k < 4) (hw8 : 8 * w + 8 ≤ L σ) {x y : BitVec 64}
    (hx : x = m.readW (la (W σ) r k) 64) (hy : y = m'.readW (laneP σ k + BitVec.ofNat 64 (8 * w)) 64) :
    St4 (m.writeW (la (W σ) r k) (x ^^^ y)) (W σ)
      (fun k' => if k' = k then xorAt (A k') (8 * r) (chunk8 σ k w) else A k') :=
  st4_xorLane h hr hk (length_chunk8 k hw8) fun d hd => by
    rw [BitVec.extractLsb'_xor, hx, hy, ← byte_readW _ _ hd, msg_word hp hf hk hw8 hd]

theorem lanePtr_ne {k : Nat} (hk : k < 4) : lanePtr k ≠ .r9 ∧ lanePtr k ≠ .r10 ∧ lanePtr k ≠ .r11 ∧
    lanePtr k ≠ .r12 ∧ lanePtr k ≠ .r26 ∧ lanePtr k ≠ .r27 ∧ lanePtr k ≠ .r28 ∧ lanePtr k ≠ .r29 ∧
    lanePtr k ≠ .r21 ∧ lanePtr k ≠ .r0 ∧ lanePtr k ≠ .r3 ∧ lanePtr k ≠ .r4 ∧ lanePtr k ∈ preserved := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega_using [hk]) with rfl | rfl | rfl | rfl <;> decide

theorem la_pair {p r : Nat} (hp2 : p < 2) (P : Addr) :
    P + BitVec.ofNat 64 (16 * r) + BitVec.ofNat 64 (oPair1 * p) = la P r (2 * p) ∧
    P + BitVec.ofNat 64 (16 * r) + BitVec.ofNat 64 (oPair1 * p + 8) = la P r (2 * p + 1) := by
  refine ⟨?_, ?_⟩
  · rw [addOf, la, show lo r (2 * p) = 16 * r + oPair1 * p by unfold lo oPair1; omega_using [hp2]]
  · rw [addOf, la, show lo r (2 * p + 1) = 16 * r + (oPair1 * p + 8) by unfold lo oPair1; omega_using [hp2]]

/-- The two states of pair `p` get their messages' next doublewords XORed
into lane `r`. -/
theorem pair_ok (hp : Thash4Pre shakeFam n σ) {p : Nat} (hp2 : p < 2) {w r : Nat} (hw8 : 8 * w + 8 ≤ L σ) (hr : r < 17)
    {A : Nat → KState} {t : State} (hwr : t.wr = σ.wr) (h28 : t.gpr .r28 = W σ + BitVec.ofNat 64 (16 * r))
    (hptr : ∀ k < 4, t.gpr (lanePtr k) = laneP σ k) (h26 : t.gpr .r26 = BitVec.ofNat 64 (8 * w))
    (hst : St4 t.mem (W σ) A) (hf : Frame (wk σ) σ.mem t.mem) :
    WP isa (.block (xorPair p)) t fun t' => (∀ g, g ≠ .r9 → g ≠ .r10 → g ≠ .r11 → g ≠ .r12 → t'.gpr g = t.gpr g) ∧
      t'.rd = t.rd ∧ t'.wr = t.wr ∧ t'.sp = t.sp ∧
      St4 t'.mem (W σ) (fun k' => if k' = 2 * p + 1 then xorAt (if k' = 2 * p then xorAt (A k') (8 * r) (chunk8 σ (2 * p) w)
          else A k') (8 * r) (chunk8 σ (2 * p + 1) w)
        else if k' = 2 * p then xorAt (A k') (8 * r) (chunk8 σ (2 * p) w) else A k') ∧
      Frame [⟨W σ, 800⟩] t.mem t'.mem := by
  have hW := work_fit' hp
  have hle : L σ ≤ str σ := hp.len_le
  have k0 : 2 * p < 4 := by omega_using [hp2]
  have k1 : 2 * p + 1 < 4 := by omega_using [hp2]
  obtain ⟨n0, n0', n0'', -, n0₂₆, -, n0₂₈, -⟩ := lanePtr_ne k0
  obtain ⟨n1, n1', n1'', -, n1₂₆, -, n1₂₈, -⟩ := lanePtr_ne k1
  obtain ⟨ea, eb⟩ := la_pair (r := r) hp2 (W σ)
  have hoff : lo r (2 * p) + 8 ≤ 800 := lo_lt (by omega_using [hr]) k0
  have hoff' : lo r (2 * p + 1) + 8 ≤ 800 := lo_lt (by omega_using [hr]) k1
  have ho : oPair1 * p < 2 ^ 15 ∧ oPair1 * p % 4 = 0 := by unfold oPair1; omega_using [hp2]
  have ho' : oPair1 * p + 8 < 2 ^ 15 ∧ (oPair1 * p + 8) % 4 = 0 := by unfold oPair1; omega_using [hp2]
  unfold xorPair
  refine wp_add fun s₁ u₁ => wp_ld (a := laneP σ (2 * p) + BitVec.ofNat 64 (8 * w)) (by decide) (by decide)
    (by rw [u₁.gpr, hptr _ k0, h26, BitVec.add_zero]) (by rw [u₁.rd, u₁.wr]; exact rd_lane hp hwr k0 (by omega_using [hw8, hle]))
    fun s₂ u₂ => wp_add fun s₃ u₃ => wp_ld (a := laneP σ (2 * p + 1) + BitVec.ofNat 64 (8 * w)) (by decide) (by decide)
    (by rw [u₃.gpr, u₂.other _ n1, u₁.other _ n1, hptr _ k1, u₂.other _ (by decide), u₁.other _ (by decide), h26,
      BitVec.add_zero]) (by rw [u₃.rd, u₃.wr, u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact rd_lane hp hwr k1 (by omega_using [hw8, hle]))
    fun s₄ u₄ => wp_ld (a := la (W σ) r (2 * p)) (by decide) ho
    (by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), h28, ea])
    (by rw [u₄.rd, u₄.wr, u₃.rd, u₃.wr, u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact rw_work hp hwr (by omega_using [hoff]))
    fun s₅ u₅ => wp_ld (a := la (W σ) r (2 * p + 1)) (by decide) ho'
    (by rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), h28, eb])
    (by rw [u₅.rd, u₅.wr, u₄.rd, u₄.wr, u₃.rd, u₃.wr, u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact rw_work hp hwr (by omega_using [hoff']))
    fun s₆ u₆ => wp_xor fun s₇ u₇ => wp_xor fun s₈ u₈ => wp_std (a := la (W σ) r (2 * p)) (by decide) ho
    (by rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide),
      u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), h28, ea])
    (by rw [u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]; exact wr_work hp hwr (by omega_using [hoff]))
    fun s₉ m₉ => wp_std (a := la (W σ) r (2 * p + 1)) (by decide) ho'
    (by rw [m₉.gpr, u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide),
      u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), h28, eb])
    (by rw [m₉.wr, u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]; exact wr_work hp hwr (by omega_using [hoff']))
    fun s₁₀ m₁₀ => wp_nil ?_
  have mem₈ : s₈.mem = t.mem := by
    rw [u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have x11 : s₈.gpr .r11 = t.mem.readW (la (W σ) r (2 * p)) 64 ^^^
      t.mem.readW (laneP σ (2 * p) + BitVec.ofNat 64 (8 * w)) 64 := by
    rw [u₈.other _ (by decide), u₇.gpr, u₆.other _ (by decide), u₅.gpr, u₆.other _ (by decide), u₅.other _ (by decide),
      u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have x12 : s₈.gpr .r12 = t.mem.readW (la (W σ) r (2 * p + 1)) 64 ^^^
      t.mem.readW (laneP σ (2 * p + 1) + BitVec.ofNat 64 (8 * w)) 64 := by
    rw [u₈.gpr, u₇.other _ (by decide), u₆.gpr, u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide),
      u₄.gpr, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have hc0 : (⟨W σ, workUsed⟩ : Region).Contains (la (W σ) r (2 * p)) (64 / 8) :=
    Offset.contains_base _ (by simp only [workUsed]; omega_using [hoff]) (by omega_using [hoff])
  have st1 := xorWord (r := r) (k := 2 * p) (w := w) hp hf hst (by omega_using [hr]) k0 hw8 rfl rfl
  have f1 : Frame (wk σ) σ.mem (t.mem.writeW (la (W σ) r (2 * p))
      (t.mem.readW (la (W σ) r (2 * p)) 64 ^^^ t.mem.readW (laneP σ (2 * p) + BitVec.ofNat 64 (8 * w)) 64)) :=
    hf.writeW List.mem_cons_self _ hc0
  have e1 : (t.mem.writeW (la (W σ) r (2 * p)) (t.mem.readW (la (W σ) r (2 * p)) 64 ^^^
      t.mem.readW (laneP σ (2 * p) + BitVec.ofNat 64 (8 * w)) 64)).readW (la (W σ) r (2 * p + 1)) 64 =
      t.mem.readW (la (W σ) r (2 * p + 1)) 64 := by
    rw [la, la, Mem.readW_writeW_sep (Offset.sep _ (by unfold lo; omega_using [hp2]) (by omega_using [hoff'])
      (by omega_using [hoff])) (by decide)]
  have st2 := xorWord (r := r) (k := 2 * p + 1) (w := w) hp hf st1 (by omega_using [hr]) k1 hw8 e1.symm rfl
  have mm : s₁₀.mem = (t.mem.writeW (la (W σ) r (2 * p)) (s₈.gpr .r11)).writeW (la (W σ) r (2 * p + 1))
      (s₈.gpr .r12) := by
    rw [m₁₀.mem, m₉.mem, m₉.gpr, mem₈]
  refine ⟨fun g h9 h10 h11 h12 => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [m₁₀.gpr, m₉.gpr, u₈.other _ h12, u₇.other _ h11, u₆.other _ h12, u₅.other _ h11, u₄.other _ h10,
      u₃.other _ h10, u₂.other _ h9, u₁.other _ h9]
  · rw [m₁₀.rd, m₉.rd, u₈.rd, u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd]
  · rw [m₁₀.wr, m₉.wr, u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]
  · rw [m₁₀.sp, m₉.sp, u₈.sp, u₇.sp, u₆.sp, u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp]
  · rw [mm, x11, x12]; exact st2
  · rw [mm]
    have hd0 : (⟨W σ, 800⟩ : Region).Contains (la (W σ) r (2 * p)) (64 / 8) :=
      Offset.contains_base _ (by omega_using [hoff]) (by omega_using [hoff])
    have hd1 : (⟨W σ, 800⟩ : Region).Contains (la (W σ) r (2 * p + 1)) (64 / 8) :=
      Offset.contains_base _ (by omega_using [hoff']) (by omega_using [hoff'])
    exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ hd0).writeW (List.mem_singleton_self _) _ hd1

/-- After a row of the loop from `Inv σ w`. -/
structure RowPost (σ : State) (w : Nat) (t : State) : Prop where
  rd : t.rd = σ.rd
  wr : t.wr = σ.wr
  sp : t.sp = σ.sp
  wreg : t.gpr .r21 = W σ
  ptr : ∀ k < 4, t.gpr (lanePtr k) = laneP σ k
  pos : t.gpr .r26 = BitVec.ofNat 64 (8 * (w + 1))
  left : t.gpr .r27 = BitVec.ofNat 64 (L σ - 8 * (w + 1))
  row : t.gpr .r28 = W σ + BitVec.ofNat 64 (16 * (w % 17) + 16)
  cnt : t.gpr .r29 = BitVec.ofNat 64 (16 - w % 17)
  st : St4 t.mem (W σ) (fun k => xorAt (Rep 136 ((msg σ k).take (8 * w))) (8 * (w % 17)) (chunk8 σ k w))
  frame : Frame (wk σ) σ.mem t.mem
  sv : ∀ p ∈ saved, t.mem.readW (W σ + BitVec.ofNat 64 p.2) 64 = σ.gpr p.1
  slr : t.mem.readW (W σ + BitVec.ofNat 64 oLr) 64 = σ.lr
  keep : ∀ r ∈ kept, t.gpr r = σ.gpr r

theorem row_eq : row = xorPair 0 ++ (xorPair 1 ++ ([.addi .r26 .r26 8, .addi .r28 .r28 16,
    .subi .r27 .r27 8, .subi .r29 .r29 1] : List Instr)) := by
  simp only [row, List.append_assoc]

theorem frame800 {m m' : Mem} (h : Frame [⟨W σ, 800⟩] m m') : Frame (wk σ) m m' :=
  h.sub fun r hr => by
    rw [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by decide)⟩

theorem frame928 {m m' : Mem} (h : Frame [⟨W σ, 928⟩] m m') : Frame (wk σ) m m' :=
  h.sub fun r hr => by
    rw [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by decide)⟩

theorem frame800_928 {m m' : Mem} (h : Frame [⟨W σ, 800⟩] m m') : Frame [⟨W σ, 928⟩] m m' :=
  h.sub fun r hr => by
    rw [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by decide)⟩

theorem readW_928 (hp : Thash4Pre shakeFam n σ) {m m' : Mem} (h : Frame [⟨W σ, 928⟩] m m') {d : Nat}
    (h1 : 928 ≤ d) (h2 : d + 8 ≤ 1024) :
    m'.readW (W σ + BitVec.ofNat 64 d) 64 = m.readW (W σ + BitVec.ofNat 64 d) 64 := by
  have hW := work_fit' hp
  exact readW_frame h fun r hr => by
    rw [List.mem_singleton] at hr; subst hr
    exact Offset.disjoint_base _ h1 (by omega_using [h2, hW])

theorem sv_frame (hp : Thash4Pre shakeFam n σ) {m m' : Mem} (h : Frame [⟨W σ, 928⟩] m m')
    (hs : ∀ p ∈ saved, m.readW (W σ + BitVec.ofNat 64 p.2) 64 = σ.gpr p.1) :
    ∀ p ∈ saved, m'.readW (W σ + BitVec.ofNat 64 p.2) 64 = σ.gpr p.1 := fun p hp' => by
  obtain ⟨i, hi, rfl⟩ := mem_saved hp'
  rw [readW_928 hp h (by simp only [oSave]; omega_using []) (by simp only [oSave]; omega_using [hi])]
  exact hs _ hp'

theorem slr_frame (hp : Thash4Pre shakeFam n σ) {m m' : Mem} (h : Frame [⟨W σ, 928⟩] m m')
    (hs : m.readW (W σ + BitVec.ofNat 64 oLr) 64 = σ.lr) : m'.readW (W σ + BitVec.ofNat 64 oLr) 64 = σ.lr := by
  rw [readW_928 hp h (by decide) (by decide)]; exact hs

theorem row_ok (hp : Thash4Pre shakeFam n σ) {w : Nat} (hw : w + 1 ≤ nw σ) {s : State} (hI : Inv σ w s) :
    WP isa (.block row) s (RowPost σ w) := by
  have hL := len_eq hp
  have hw8 : 8 * w + 8 ≤ L σ := by omega_using [hL, hw]
  have hr : w % 17 < 17 := Nat.mod_lt _ (by decide)
  rw [row_eq]
  refine WP.block_append (WP.mono (pair_ok hp (p := 0) (by decide) hw8 hr hI.wr hI.row hI.ptr hI.pos hI.st hI.frame)
    fun t₀ ⟨g₀, r₀, w₀, p₀, l₀, f₀⟩ => ?_)
  have g₀' : ∀ g, g ≠ .r9 → g ≠ .r10 → g ≠ .r11 → g ≠ .r12 → t₀.gpr g = s.gpr g := g₀
  refine WP.block_append (WP.mono (pair_ok hp (p := 1) (by decide) hw8 hr (by rw [w₀, hI.wr])
    (by rw [g₀' _ (by decide) (by decide) (by decide) (by decide), hI.row])
    (fun k hk => by obtain ⟨h9, h10, h11, h12, -⟩ := lanePtr_ne hk; rw [g₀' _ h9 h10 h11 h12, hI.ptr k hk])
    (by rw [g₀' _ (by decide) (by decide) (by decide) (by decide), hI.pos]) l₀ (hI.frame.trans (frame800 f₀)))
    fun t₁ ⟨g₁, r₁, w₁, p₁, l₁, f₁⟩ => ?_)
  have g : ∀ r, r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → r ≠ .r12 → t₁.gpr r = s.gpr r := fun r h9 h10 h11 h12 => by
    rw [g₁ _ h9 h10 h11 h12, g₀' _ h9 h10 h11 h12]
  refine wp_addi (by decide) (by decide) fun u₄ v₄ => wp_addi (by decide) (by decide) fun u₅ v₅ =>
    wp_subi (by decide) (by decide) fun u₆ v₆ => wp_subi (by decide) (by decide) fun u₇ v₇ => wp_nil ?_
  have hm : u₇.mem = t₁.mem := by rw [v₇.mem, v₆.mem, v₅.mem, v₄.mem]
  have fT : Frame [⟨W σ, 800⟩] s.mem u₇.mem := by rw [hm]; exact f₀.trans f₁
  have gk : ∀ r, r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → r ≠ .r12 → r ≠ .r26 → r ≠ .r27 → r ≠ .r28 → r ≠ .r29 →
      u₇.gpr r = s.gpr r := fun r h9 h10 h11 h12 h26 h27 h28 h29 => by
    rw [v₇.other _ h29, v₆.other _ h27, v₅.other _ h28, v₄.other _ h26, g _ h9 h10 h11 h12]
  refine ⟨by rw [v₇.rd, v₆.rd, v₅.rd, v₄.rd, r₁, r₀, hI.rd], by rw [v₇.wr, v₆.wr, v₅.wr, v₄.wr, w₁, w₀, hI.wr],
    by rw [v₇.sp, v₆.sp, v₅.sp, v₄.sp, p₁, p₀, hI.sp], ?_, fun k hk => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun r hr' => ?_⟩
  · rw [gk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hI.wreg]
  · obtain ⟨h9, h10, h11, h12, h26, h27, h28, h29, -⟩ := lanePtr_ne hk
    rw [gk _ h9 h10 h11 h12 h26 h27 h28 h29, hI.ptr k hk]
  · rw [v₇.other _ (by decide), v₆.other _ (by decide), v₅.other _ (by decide), v₄.gpr,
      g _ (by decide) (by decide) (by decide) (by decide), hI.pos, ← BitVec.ofNat_add, Nat.mul_succ]
  · rw [v₇.other _ (by decide), v₆.gpr, v₅.other _ (by decide), v₄.other _ (by decide),
      g _ (by decide) (by decide) (by decide) (by decide), hI.left, Proof.Sha3.sub_ofNat (by omega_using [hw8])]
    congr 1
  · rw [v₇.other _ (by decide), v₆.other _ (by decide), v₅.gpr, v₄.other _ (by decide),
      g _ (by decide) (by decide) (by decide) (by decide), hI.row, addOf]
  · rw [v₇.gpr, v₆.other _ (by decide), v₅.other _ (by decide), v₄.other _ (by decide),
      g _ (by decide) (by decide) (by decide) (by decide), hI.cnt, Proof.Sha3.sub_ofNat (by omega_using [hr])]
    congr 1; omega_using []
  · rw [hm]
    refine st4_congr l₁ fun k hk => ?_
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega_using [hk]) with rfl | rfl | rfl | rfl <;> simp
  · exact hI.frame.trans (frame800 fT)
  · exact sv_frame hp (frame800_928 fT) hI.sv
  · exact slr_frame hp (frame800_928 fT) hI.slr
  · rw [gk _ (kept_ne hr' (by decide)) (kept_ne hr' (by decide)) (kept_ne hr' (by decide)) (kept_ne hr' (by decide))
      (kept_ne hr' (by decide)) (kept_ne hr' (by decide)) (kept_ne hr' (by decide)) (kept_ne hr' (by decide)),
      hI.keep r hr']

/-! ## The permutation -/

/-- A call of the two-way permutation on pair `q` of the four states. -/
theorem permAt_ok (hp : Thash4Pre shakeFam n σ) {q : Nat} (hq : q < 2) {u : State} (hwr : u.wr = σ.wr)
    (h21 : u.gpr .r21 = W σ) {Q : State → Prop}
    (k : ∀ v, v.rd = u.rd → v.wr = u.wr → v.sp = u.sp →
      Frame [Proof.Sha3.PPC64LE.X2.pairR (W σ + BitVec.ofNat 64 (400 * q)),
        Proof.Sha3.PPC64LE.X2.scrR (W σ + BitVec.ofNat 64 oX2)] u.mem v.mem →
      (∀ r ∈ preserved, v.gpr r = u.gpr r) →
      (∀ j < 2, stateX2At v.mem (W σ + BitVec.ofNat 64 (400 * q)) j =
        keccakF (stateX2At u.mem (W σ + BitVec.ofNat 64 (400 * q)) j)) → Q v) :
    WP isa (permAt (400 * q)) u Q := by
  have hW := work_fit' hp
  unfold permAt
  refine WP.seq (wp_addi (by decide) (by omega_using [hq]) fun u₁ v₁ => wp_addi (by decide) (by decide)
    fun u₂ v₂ => wp_nil ?_)
  have n34 : ∀ r ∈ preserved, r ≠ .r3 ∧ r ≠ .r4 := by decide
  refine call_x2 (by rw [v₂.other _ (by decide), v₁.gpr, h21]) (by rw [v₂.gpr, v₁.other _ (by decide), h21])
    ?_ ?_ fun v hr hw hsp hf hpres hx => k v (by rw [hr, v₂.rd, v₁.rd]) (by rw [hw, v₂.wr, v₁.wr])
      (by rw [hsp, v₂.sp, v₁.sp]) (by rw [v₂.mem, v₁.mem] at hf; exact hf)
      (fun r hr' => by rw [hpres r hr', v₂.other _ (n34 r hr').2, v₁.other _ (n34 r hr').1])
      (by rw [v₂.mem, v₁.mem] at hx; exact hx)
  · show Region.Disjoint ⟨W σ + BitVec.ofNat 64 (400 * q), 400⟩ ⟨W σ + BitVec.ofNat 64 800, 128⟩
    exact Offset.disjoint _ (.inl (by omega_using [hq])) (by omega_using [hq, hW]) (by omega_using [hW])
  · have hw2 : u₂.wr = σ.wr := by rw [v₂.wr, v₁.wr, hwr]
    exact Covers.pair (Covers.one (wr_work hp hw2 (d := 400 * q) (k := 400) (by omega_using [hq])))
      (Covers.one (wr_work hp hw2 (d := 800) (k := 128) (by decide)))

/-- The four states permuted, two calls of the two-way permutation. -/
theorem perm_ok (hp : Thash4Pre shakeFam n σ) {u : State} (hwr : u.wr = σ.wr) (h21 : u.gpr .r21 = W σ)
    {X : Nat → KState} (hst : St4 u.mem (W σ) X) :
    WP isa perm u fun v => St4 v.mem (W σ) (fun k => keccakF (X k)) ∧ Frame [⟨W σ, 928⟩] u.mem v.mem ∧
      v.rd = u.rd ∧ v.wr = u.wr ∧ v.sp = u.sp ∧ (∀ r ∈ preserved, v.gpr r = u.gpr r) := by
  have hW := work_fit' hp
  have sub : ∀ q < 2, ∀ r ∈ [Proof.Sha3.PPC64LE.X2.pairR (W σ + BitVec.ofNat 64 (400 * q)),
      Proof.Sha3.PPC64LE.X2.scrR (W σ + BitVec.ofNat 64 oX2)], ∃ r' ∈ [(⟨W σ, 928⟩ : Region)], r.Sub r' := by
    intro q hq r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    rcases hr with rfl | rfl
    · exact Offset.sub_base _ (by omega_using [hq])
    · exact Offset.sub_base (n := 128) _ (by decide)
  have dis : ∀ q < 2, ∀ q' < 2, q ≠ q' → ∀ r ∈ [Proof.Sha3.PPC64LE.X2.pairR (W σ + BitVec.ofNat 64 (400 * q')),
      Proof.Sha3.PPC64LE.X2.scrR (W σ + BitVec.ofNat 64 oX2)],
      (Proof.Sha3.PPC64LE.X2.pairR (W σ + BitVec.ofNat 64 (400 * q))).Disjoint r := by
    intro q hq q' hq' hne r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Offset.disjoint (n := 400) (k := 400) _ (by omega_using [hq, hq', hne]) (by omega_using [hq, hW])
        (by omega_using [hq', hW])
    · exact Offset.disjoint (n := 400) (k := 128) (e := 800) _ (.inl (by omega_using [hq])) (by omega_using [hq, hW])
        (by omega_using [hW])
  show WP isa (.seq (permAt (400 * 0)) (permAt (400 * 1))) u _
  refine WP.seq (permAt_ok hp (by decide) hwr h21 fun t r₁ w₁ p₁ f₁ g₁ x₁ => ?_)
  refine permAt_ok hp (by decide) (by rw [w₁, hwr]) (by rw [g₁ _ (by decide), h21]) fun v r₂ w₂ p₂ f₂ g₂ x₂ => ?_
  refine ⟨st4_of_x2 fun q hq j hj => ?_, (f₁.sub (sub 0 (by decide))).trans (f₂.sub (sub 1 (by decide))),
    by rw [r₂, r₁], by rw [w₂, w₁], by rw [p₂, p₁], fun r hr => by rw [g₂ r hr, g₁ r hr]⟩
  rcases (show q = 0 ∨ q = 1 by omega_using [hq]) with rfl | rfl
  · rw [Proof.Sha3.PPC64LE.X2.stateX2_frame f₂ (dis 0 (by decide) 1 (by decide) (by decide)) hj, x₁ j hj,
      st4_x2 hst (by decide) hj]
  · rw [x₂ j hj, Proof.Sha3.PPC64LE.X2.stateX2_frame f₁ (dis 1 (by decide) 0 (by decide) (by decide)) hj,
      st4_x2 hst (by decide) hj]

/-! ## The loop -/

theorem rep_step {w : Nat} (hw8 : 8 * w + 8 ≤ L σ) (k : Nat) :
    Rep 136 ((msg σ k).take (8 * (w + 1))) =
      if w % 17 = 16 then keccakF (xorAt (Rep 136 ((msg σ k).take (8 * w))) (8 * (w % 17)) (chunk8 σ k w))
      else xorAt (Rep 136 ((msg σ k).take (8 * w))) (8 * (w % 17)) (chunk8 σ k w) := by
  have hl : ((msg σ k).take (8 * w)).length = 8 * w := by
    rw [List.length_take, length_msg]; omega_using [hw8]
  have hm : ((msg σ k).take (8 * w)).length % 136 = 8 * (w % 17) := by rw [hl]; omega_using []
  rw [show 8 * (w + 1) = 8 * w + 8 by omega_using [], List.take_add,
    rep_append (by decide) (by decide) _ _ (by rw [length_chunk8 k hw8]; decide)
      (by rw [hm, length_chunk8 k hw8]; omega_using []),
    hm, length_chunk8 k hw8]
  by_cases h : w % 17 = 16
  · rw [ite_eq_left (show 8 * (w % 17) + 8 = 136 by omega_using [h]), ite_eq_left h]
  · rw [ite_eq_right (show ¬ 8 * (w % 17) + 8 = 136 by omega_using [h]), ite_eq_right h]

theorem body_ok (hp : Thash4Pre shakeFam n σ) {w : Nat} (hw : w + 1 ≤ nw σ) {s : State} (hI : Inv σ w s) :
    WP isa body s (Inv σ (w + 1)) := by
  have hL := len_eq hp
  have hw8 : 8 * w + 8 ≤ L σ := by omega_using [hL, hw]
  have hr : w % 17 < 17 := Nat.mod_lt _ (by decide)
  unfold body
  refine WP.seq (WP.mono (row_ok hp hw hI) fun t ht => ?_)
  refine WP.ite (decide (w % 17 = 16)) (by
      rw [show isa.eval (.zero .d .r29) t = _ from eval_zero t .r29, ht.cnt, Proof.Sha3.ofNat_beq_zero (by omega_using [hr])]
      congr 1; simp only [decide_eq_decide]; omega_using [hr]) (fun hb => ?_) (fun hb => ?_)
  · have h16 : w % 17 = 16 := of_decide_eq_true hb
    unfold permuteKeep
    refine WP.seq (WP.mono (perm_ok hp ht.wr ht.wreg ht.st) fun v ⟨lv, fv, rv, wv, pv, gv⟩ => ?_)
    refine wp_mov (by decide) fun v₁ u₁ => wp_li (by decide) fun v₂ u₂ => wp_nil ?_
    have g : ∀ r, r ≠ .r28 → r ≠ .r29 → r ∈ preserved → v₂.gpr r = t.gpr r := fun r h28 h29 hv => by
      rw [u₂.other _ h29, u₁.other _ h28, gv r hv]
    refine ⟨by rw [u₂.rd, u₁.rd, rv, ht.rd], by rw [u₂.wr, u₁.wr, wv, ht.wr], by rw [u₂.sp, u₁.sp, pv, ht.sp],
      by rw [g _ (by decide) (by decide) (by decide), ht.wreg], fun k hk => ?_,
      by rw [g _ (by decide) (by decide) (by decide), ht.pos], ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr' => ?_⟩
    · obtain ⟨-, -, -, -, -, -, h28, h29, -, -, -, -, hv⟩ := lanePtr_ne hk
      rw [g _ h28 h29 hv, ht.ptr k hk]
    · rw [g _ (by decide) (by decide) (by decide), ht.left]
    · rw [u₂.other _ (by decide), u₁.gpr, gv _ (by decide), ht.wreg, show 16 * ((w + 1) % 17) = 0 by omega_using [h16]]
      simp
    · rw [u₂.gpr, show (w + 1) % 17 = 0 by omega_using [h16]]
    · rw [u₂.mem, u₁.mem]
      exact st4_congr lv fun k _ => by rw [rep_step hw8 k, ite_eq_left h16]
    · rw [u₂.mem, u₁.mem]; exact ht.frame.trans (frame928 fv)
    · rw [u₂.mem, u₁.mem]; exact sv_frame hp fv ht.sv
    · rw [u₂.mem, u₁.mem]; exact slr_frame hp fv ht.slr
    · rw [g _ (kept_ne hr' (by decide)) (kept_ne hr' (by decide)) (kept_pres r hr'), ht.keep r hr']
  · have h16 : ¬ w % 17 = 16 := fun h => by simp [h] at hb
    refine wp_nil ⟨ht.rd, ht.wr, ht.sp, ht.wreg, ht.ptr, ht.pos, ht.left, ?_, ?_, ?_, ht.frame, ht.sv, ht.slr,
      ht.keep⟩
    · rw [ht.row, show 16 * ((w + 1) % 17) = 16 * (w % 17) + 16 by omega_using [h16]]
    · rw [ht.cnt, show 17 - (w + 1) % 17 = 16 - w % 17 by omega_using [h16, hr]]
    · exact st4_congr ht.st fun k _ => by rw [rep_step hw8 k, ite_eq_right h16]

theorem loop_ok (hp : Thash4Pre shakeFam n σ) {s : State} (hI : Inv σ 0 s) :
    WP isa (.loop body (.nonzero .d .r27)) s (Inv σ (nw σ)) := by
  have hL := len_eq hp
  have h0 : 0 < L σ := hp.len_pos
  have hpos : 1 ≤ nw σ := by omega_using [h0, hL]
  refine WP.loop (M := isa) (Q := Inv σ (nw σ))
    (fun (m : Nat) (t : State) => ∃ w, m = nw σ - w ∧ w + 1 ≤ nw σ ∧ Inv σ w t) ?_ (nw σ) s ⟨0, rfl, hpos, hI⟩
  rintro m t ⟨w, rfl, hw, hIw⟩
  refine WP.mono (body_ok hp hw hIw) fun t' h1 => ?_
  have hlt : L σ - 8 * (w + 1) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (σ.gpr .r5).isLt
  have ev : isa.eval (.nonzero .d .r27) t' = some (decide (w + 1 ≠ nw σ)) := by
    rw [show isa.eval (.nonzero .d .r27) t' = _ from eval_nonzero t' .r27, h1.left]
    have := Proof.Sha3.ofNat_beq_zero hlt
    simp only [bne, this]
    congr 1; rw [← decide_not]; simp only [decide_eq_decide]; omega_using [hL, hw]
  by_cases e : w + 1 = nw σ
  · exact Or.inl ⟨by rw [ev]; simp [e], e ▸ h1⟩
  · exact Or.inr ⟨by rw [ev]; simp [e], _, by omega_using [hw, e], w + 1, rfl, by omega_using [hw, e], h1⟩

/-! ## The padding -/

/-- Writing lane `i` of state `k`, its bytes those of the lane with `b`
XORed into byte `d₀`. -/
theorem st4_xorByte {m : Mem} {p : Addr} {A : Nat → KState} (h : St4 m p A) {i k d₀ : Nat}
    (hi : i < 25) (hk : k < 4) (hd₀ : d₀ < 8) {v : BitVec 64} {b : Byte}
    (hv : ∀ d < 8, v.extractLsb' (8 * d) 8 = m (la p i k + BitVec.ofNat 64 d) ^^^ (if d = d₀ then b else 0)) :
    St4 (m.writeW (la p i k) v) p (fun k' => if k' = k then xorByte (A k') (8 * i + d₀) b else A k') := by
  refine st4_of_bytes fun k' hk' q hq => ?_
  by_cases c : k' = k ∧ q / 8 = i
  · obtain ⟨rfl, hqi⟩ := c
    have e : ba p k' q = la p i k' + BitVec.ofNat 64 (q % 8) := by
      rw [la_byte _ (by omega_using []), ← hqi, show 8 * (q / 8) + q % 8 = q by omega_using []]
    rw [e, writeW_in _ _ _ (by omega_using []), hv _ (by omega_using []), la_byte _ (by omega_using []),
      ← hqi, show 8 * (q / 8) + q % 8 = q by omega_using [], byte_of_st4 h hk hq, ite_eq_left rfl,
      byteOf_xorByte _ _ _ hq]
    by_cases e2 : q % 8 = d₀
    · rw [ite_eq_left e2, ite_eq_left (by omega_using [e2])]
    · rw [ite_eq_right e2, ite_eq_right (by omega_using [e2])]; exact BitVec.xor_zero
  · have hne : 8 ≤ (ba p k' q - la p i k).toNat := by
      have h1 := ba_lt hk' hq
      have h2 := lo_lt hi hk
      simp only [ba, la, lo] at h1 h2 ⊢
      rw [Offset.sub_toNat' _ (by omega_using [h1, h2, hk, hk', hq, hi]) (by omega_using [h1, h2, hk, hk', hq, hi])]
      split <;> rename_i hs <;> omega_using [c, hi, hk, hk', hq, hs]
    rw [writeW_out _ _ _ hne, byte_of_st4 h hk' hq]
    by_cases e : k' = k
    · subst e
      rw [ite_eq_left rfl, byteOf_xorByte _ _ _ hq, ite_eq_right (by omega_using [c, hd₀])]
    · rw [ite_eq_right e]

/-- One lane of the padding. -/
def padL (b : Reg) (o : Nat) : List Instr := [.load .d .r9 b o, .logic .xor .r9 .r9 .r10, .store .d .r9 b o]

theorem padAll_ok (hp : Thash4Pre shakeFam n σ) {b : Reg} (hb9 : b ≠ .r9) (hb0 : b ≠ .r0) {off : Nat → Nat}
    {r d₀ : Nat} (hr : r < 25) (hd₀ : d₀ < 8) {byte : Byte} {c : BitVec 64}
    (hc : ∀ d < 8, c.extractLsb' (8 * d) 8 = if d = d₀ then byte else 0)
    (ho : ∀ k < 4, off k < 2 ^ 15 ∧ off k % 4 = 0) :
    ∀ j ≤ 4, ∀ (t : State) (A : Nat → KState), t.gpr .r10 = c → t.wr = σ.wr →
      (∀ k < 4, t.gpr b + BitVec.ofNat 64 (off k) = la (W σ) r k) → St4 t.mem (W σ) A →
      WP isa (.block ((List.range j).flatMap fun k => padL b (off k))) t fun t' =>
        St4 t'.mem (W σ) (fun k => if k < j then xorByte (A k) (8 * r + d₀) byte else A k) ∧
        (∀ g, g ≠ .r9 → t'.gpr g = t.gpr g) ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧ t'.sp = t.sp ∧
        Frame [⟨W σ, 800⟩] t.mem t'.mem := by
  intro j
  induction j with
  | zero =>
    intro _ t A _ _ _ hst
    exact wp_nil ⟨st4_congr hst fun k _ => by simp, fun _ _ => rfl, rfl, rfl, rfl, Frame.refl _ _⟩
  | succ j ih =>
    intro hj t A h10 hw hb hst
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega_using [hj]) t A h10 hw hb hst)
      fun t₁ ⟨l₁, g₁, r₁, w₁, p₁, f₁⟩ => ?_)
    have hj4 : j < 4 := by omega_using [hj]
    have hoff := lo_lt (i := r) (k := j) hr hj4
    have ha : t₁.gpr b + BitVec.ofNat 64 (off j) = la (W σ) r j := by rw [g₁ _ hb9, hb j hj4]
    refine wp_ld (a := la (W σ) r j) hb0 (ho j hj4) ha
      (by rw [r₁, w₁, la]; exact rw_work hp hw (by omega_using [hoff])) fun t₂ u₂ => ?_
    refine wp_xor fun t₃ u₃ => wp_std (a := la (W σ) r j) hb0 (ho j hj4)
      (by rw [u₃.other _ hb9, u₂.other _ hb9, ha])
      (by rw [u₃.wr, u₂.wr, w₁, la]; exact wr_work hp hw (by omega_using [hoff])) fun t₄ m₄ => wp_nil ?_
    have x9 : t₃.gpr .r9 = t₁.mem.readW (la (W σ) r j) 64 ^^^ c := by
      rw [u₃.gpr, u₂.gpr, u₂.other _ (by decide), g₁ _ (by decide), h10]
    have hm : t₃.mem = t₁.mem := by rw [u₃.mem, u₂.mem]
    refine ⟨?_, fun g hg => by rw [m₄.gpr, u₃.other _ hg, u₂.other _ hg, g₁ _ hg],
      by rw [m₄.rd, u₃.rd, u₂.rd, r₁], by rw [m₄.wr, u₃.wr, u₂.wr, w₁], by rw [m₄.sp, u₃.sp, u₂.sp, p₁], ?_⟩
    · rw [m₄.mem, hm, x9]
      refine st4_congr (st4_xorByte l₁ hr hj4 hd₀ fun d hd => by
        rw [BitVec.extractLsb'_xor, ← byte_readW _ _ hd, hc d hd]) fun k hk => ?_
      by_cases e : k = j
      · subst e; simp
      · rw [ite_eq_right e]
        simp only [show (k < j) = (k < j + 1) from propext ⟨fun h => by omega_using [h], fun h => by omega_using [h, e]⟩]
    · rw [m₄.mem, hm]
      exact f₁.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hoff]) (by omega_using [hoff]))

theorem pad_eq : pad = .li .r10 0x1f :: ((List.range 4).flatMap fun k => padL .r28 (lo 0 k)) ++
    .li .r10 0x80 :: .lsl .r10 .r10 56 :: ((List.range 4).flatMap fun k => padL .r21 (lo 16 k)) := rfl

theorem bytes_1f : ∀ d < 8, (BitVec.ofNat 64 0x1f).extractLsb' (8 * d) 8 = if d = 0 then (0x1f : Byte) else 0 := by
  decide

theorem bytes_80 : ∀ d < 8, (BitVec.ofNat 64 0x80 <<< 56).extractLsb' (8 * d) 8 =
    if d = 7 then (0x80 : Byte) else 0 := by decide

theorem lo_ok : ∀ i < 25, ∀ k < 4, lo i k < 2 ^ 15 ∧ lo i k % 4 = 0 := by decide

/-- The padded states, whose permutation's first bytes are the outputs. -/
abbrev padded (M : List Byte) : KState := xorByte (xorByte (Rep 136 M) (M.length % 136) 0x1f) 135 0x80

/-- After the padding. -/
structure PadPost (σ : State) (t : State) : Prop where
  rd : t.rd = σ.rd
  wr : t.wr = σ.wr
  sp : t.sp = σ.sp
  wreg : t.gpr .r21 = W σ
  ptr : ∀ k < 4, t.gpr (lanePtr k) = laneP σ k
  st : St4 t.mem (W σ) (fun k => padded (msg σ k))
  frame : Frame (wk σ) σ.mem t.mem
  sv : ∀ p ∈ saved, t.mem.readW (W σ + BitVec.ofNat 64 p.2) 64 = σ.gpr p.1
  slr : t.mem.readW (W σ + BitVec.ofNat 64 oLr) 64 = σ.lr
  keep : ∀ r ∈ kept, t.gpr r = σ.gpr r

theorem pad_ok (hp : Thash4Pre shakeFam n σ) {s : State} (hI : Inv σ (nw σ) s) : WP isa (.block pad) s (PadPost σ) := by
  have hL := len_eq hp
  have hr : nw σ % 17 < 17 := Nat.mod_lt _ (by decide)
  have htake : ∀ k, (msg σ k).take (8 * nw σ) = msg σ k := fun k => by
    rw [List.take_of_length_le (by rw [length_msg]; omega_using [hL])]
  rw [pad_eq]
  refine wp_li (by decide) fun s₁ u₁ => ?_
  refine WP.block_append (WP.mono (padAll_ok hp (b := .r28) (by decide) (by decide) (off := fun k => lo 0 k)
    (r := nw σ % 17) (d₀ := 0) (by omega_using [hr]) (by decide) bytes_1f (fun k hk => lo_ok 0 (by decide) k hk)
    4 (Nat.le_refl _) s₁ (fun k => Rep 136 ((msg σ k).take (8 * nw σ))) u₁.gpr
    (by rw [u₁.wr, hI.wr]) (fun k hk => by
      rw [u₁.other _ (by decide), hI.row, addOf, la, show lo (nw σ % 17) k = 16 * (nw σ % 17) + lo 0 k by
        unfold lo; omega_using []]) (by rw [u₁.mem]; exact hI.st)) fun t₁ ⟨l₁, g₁, r₁, w₁, p₁, f₁⟩ => ?_)
  refine wp_li (by decide) fun s₂ u₂ => wp_lsl (by decide) fun s₃ u₃ => ?_
  refine WP.mono (padAll_ok hp (b := .r21) (by decide) (by decide) (off := fun k => lo 16 k) (r := 16) (d₀ := 7)
    (by decide) (by decide) bytes_80 (fun k hk => lo_ok 16 (by decide) k hk) 4 (Nat.le_refl _) s₃
    (fun k => if k < 4 then xorByte (Rep 136 ((msg σ k).take (8 * nw σ))) (8 * (nw σ % 17) + 0) 0x1f
      else Rep 136 ((msg σ k).take (8 * nw σ))) (by rw [u₃.gpr, u₂.gpr])
    (by rw [u₃.wr, u₂.wr, w₁, u₁.wr, hI.wr]) (fun k hk => by
      rw [u₃.other _ (by decide), u₂.other _ (by decide), g₁ _ (by decide), u₁.other _ (by decide), hI.wreg])
    (by rw [u₃.mem, u₂.mem]; exact l₁))
    fun t₂ ⟨l₂, g₂, r₂, w₂, p₂, f₂⟩ => ?_
  have g : ∀ r, r ≠ .r9 → r ≠ .r10 → t₂.gpr r = s.gpr r := fun r h9 h10 => by
    rw [g₂ _ h9, u₃.other _ h10, u₂.other _ h10, g₁ _ h9, u₁.other _ h10]
  have fT : Frame [⟨W σ, 800⟩] s.mem t₂.mem := by
    rw [u₁.mem] at f₁; rw [u₃.mem, u₂.mem] at f₂; exact f₁.trans f₂
  refine ⟨by rw [r₂, u₃.rd, u₂.rd, r₁, u₁.rd, hI.rd], by rw [w₂, u₃.wr, u₂.wr, w₁, u₁.wr, hI.wr],
    by rw [p₂, u₃.sp, u₂.sp, p₁, u₁.sp, hI.sp], by rw [g _ (by decide) (by decide), hI.wreg], fun k hk => ?_, ?_,
    hI.frame.trans (frame800 fT), sv_frame hp (frame800_928 fT) hI.sv, slr_frame hp (frame800_928 fT) hI.slr,
    fun r hr' => by rw [g _ (kept_ne hr' (by decide)) (kept_ne hr' (by decide)), hI.keep r hr']⟩
  · obtain ⟨h9, h10, -⟩ := lanePtr_ne hk
    rw [g _ h9 h10, hI.ptr k hk]
  · refine st4_congr l₂ fun k hk => ?_
    rw [ite_eq_left hk, ite_eq_left hk, htake, padded, length_msg, hL, show 8 * 16 + 7 = 135 from rfl,
      show 8 * nw σ % 136 = 8 * (nw σ % 17) + 0 by omega_using []]

/-! ## The outputs -/

/-- Doubleword `i` of output `k`. -/
abbrev oaddr (σ : State) (n k i : Nat) : Addr := inp σ + BitVec.ofNat 64 (k * str σ + (n + 32) + 8 * i)

theorem outAt_word (hp : Thash4Pre shakeFam n σ) (k i : Nat) : outAt σ k + BitVec.ofNat 64 (8 * i) = oaddr σ n k i := by
  rw [outAt, hp.out_eq, addOf, addOf]
  exact congrArg (fun x => σ.gpr .r3 + BitVec.ofNat 64 x) (by simp only [str]; omega_using [])

theorem laneP_word (k i : Nat) : laneP σ k + BitVec.ofNat 64 (n + 32 + 8 * i) = oaddr σ n k i := by
  rw [laneP, addOf]
  exact congrArg (fun x => inp σ + BitVec.ofNat 64 x) (by omega_using [])

theorem out_off (hp : Thash4Pre shakeFam n σ) {k i : Nat} (hk : k < 4) (hi : 8 * i + 8 ≤ n) :
    k * str σ + (n + 32) + 8 * i + 8 ≤ 4 * str σ ∧ 4 * str σ ≤ 2 ^ 64 := by
  have h := hp.out_fit
  have h2 := kstr_le (σ := σ) hk
  exact ⟨by simp only [str] at h h2 ⊢; omega_using [h, h2, hi], str_lt hp⟩

/-- The regions of the outputs. -/
abbrev outsR (σ : State) (n : Nat) : List Region := (List.range 4).map fun k => ⟨outAt σ k, n⟩

theorem out_mem {k : Nat} (hk : k < 4) : (⟨outAt σ k, n⟩ : Region) ∈ outsR σ n :=
  List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩

theorem out_contains (hp : Thash4Pre shakeFam n σ) (hn : n ≤ 32) {k i : Nat} (hi : 8 * i + 8 ≤ n) :
    (⟨outAt σ k, n⟩ : Region).Contains (oaddr σ n k i) (64 / 8) := by
  rw [← outAt_word hp]; exact Offset.contains_base _ hi (by omega_using [hi, hn])

/-- Outputs `k` and `k'` are different doublewords. -/
theorem out_sep (hp : Thash4Pre shakeFam n σ) {k k' i i' : Nat} (hk : k < 4) (hk' : k' < 4) (hi : 8 * i + 8 ≤ n)
    (hi' : 8 * i' + 8 ≤ n) (h : k ≠ k' ∨ i ≠ i') : Mem.Sep (oaddr σ n k i) 8 (oaddr σ n k' i') 8 := by
  obtain ⟨a1, a2⟩ := out_off hp hk hi
  obtain ⟨b1, -⟩ := out_off hp hk' hi'
  have hf := hp.out_fit
  refine Offset.sep _ ?_ (by omega_using [a1, a2]) (by omega_using [b1, a2])
  by_cases e : k = k'
  · subst e; rcases h with h | h
    · exact absurd rfl h
    · omega_using [h]
  · have h : k ≠ k' := e
    rcases Nat.lt_or_gt_of_ne h with c | c
    · have := Nat.mul_le_mul_right (str σ) (show k + 1 ≤ k' by omega_using [c])
      rw [Nat.succ_mul] at this; simp only [str] at hf this ⊢; omega_using [this, hf, hi, hi']
    · have := Nat.mul_le_mul_right (str σ) (show k' + 1 ≤ k by omega_using [c])
      rw [Nat.succ_mul] at this; simp only [str] at hf this ⊢; omega_using [this, hf, hi, hi']

/-- The output doublewords written so far. -/
def OutW (σ : State) (n : Nat) (F : Nat → KState) (m : Mem) (k j : Nat) : Prop :=
  ∀ i < j, m.readW (oaddr σ n k i) 64 = (F k)[i]!

theorem outAt_eq (hp : Thash4Pre shakeFam n σ) (k : Nat) : outAt σ k = inp σ + BitVec.ofNat 64 (k * str σ + (n + 32)) := by
  rw [outAt, hp.out_eq, addOf, Nat.add_comm]

/-- The work is not an output. -/
theorem work_out (hp : Thash4Pre shakeFam n σ) {k : Nat} (hk : k < 4) {d m : Nat} (hd : d + m ≤ 1024) :
    Region.Disjoint ⟨W σ + BitVec.ofNat 64 d, m⟩ ⟨outAt σ k, n⟩ := by
  have hf := hp.out_fit
  have h2 := kstr_le (σ := σ) hk
  refine ((hp.lanes_work.sub_left ?_).sub_right ?_).symm
  · rw [outAt_eq hp]; exact Offset.sub_base _ (by simp only [str] at hf h2 ⊢; omega_using [hf, h2])
  · exact Offset.sub_base _ (by simp only [VG.Proof.SlhDsa.PPC64LE.workLen]; omega_using [hd])

theorem extractPair_ok (hp : Thash4Pre shakeFam n σ) (hn : n ≤ 32) (hn8 : n % 8 = 0) {p : Nat} (hp2 : p < 2)
    {F : Nat → KState} :
    ∀ j ≤ n / 8, ∀ t : State, t.gpr .r21 = W σ → (∀ k < 4, t.gpr (lanePtr k) = laneP σ k) → t.wr = σ.wr →
      St4 t.mem (W σ) F →
      WP isa (.block ((List.range j).flatMap fun i => [.load .d .r9 .r21 (oPair1 * p + 16 * i),
          .load .d .r10 .r21 (oPair1 * p + 16 * i + 8), .store .d .r9 (lanePtr (2 * p)) (n + 32 + 8 * i),
          .store .d .r10 (lanePtr (2 * p + 1)) (n + 32 + 8 * i)])) t
        fun t' => (∀ g, g ≠ .r9 → g ≠ .r10 → t'.gpr g = t.gpr g) ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧
          t'.sp = t.sp ∧ OutW σ n F t'.mem (2 * p) j ∧ OutW σ n F t'.mem (2 * p + 1) j ∧
          Frame [⟨outAt σ (2 * p), n⟩, ⟨outAt σ (2 * p + 1), n⟩] t.mem t'.mem := by
  have k0 : 2 * p < 4 := by omega_using [hp2]
  have k1 : 2 * p + 1 < 4 := by omega_using [hp2]
  obtain ⟨n0, n0', -, -, -, -, -, -, -, n0r0, -⟩ := lanePtr_ne k0
  obtain ⟨n1, n1', -, -, -, -, -, -, -, n1r0, -⟩ := lanePtr_ne k1
  intro j
  induction j with
  | zero =>
    intro _ t _ _ _ _
    exact wp_nil ⟨fun _ _ _ => rfl, rfl, rfl, rfl, fun i hi => absurd hi (by omega_using []),
      fun i hi => absurd hi (by omega_using []), Frame.refl _ _⟩
  | succ j ih =>
    intro hj t h21 hptr hw hst
    have hj8 : 8 * j + 8 ≤ n := by omega_using [hj]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega_using [hj]) t h21 hptr hw hst)
      fun t₁ ⟨g₁, r₁, w₁, p₁, o₁, o₁', f₁⟩ => ?_)
    have hoff : lo j (2 * p) + 8 ≤ 800 := lo_lt (by omega_using [hj, hn]) k0
    have hoff' : lo j (2 * p + 1) + 8 ≤ 800 := lo_lt (by omega_using [hj, hn]) k1
    have ea : W σ + BitVec.ofNat 64 (oPair1 * p + 16 * j) = la (W σ) j (2 * p) :=
      congrArg (fun x => W σ + BitVec.ofNat 64 x) (by unfold lo oPair1; omega_using [hp2])
    have eb : W σ + BitVec.ofNat 64 (oPair1 * p + 16 * j + 8) = la (W σ) j (2 * p + 1) :=
      congrArg (fun x => W σ + BitVec.ofNat 64 x) (by unfold lo oPair1; omega_using [hp2])
    have hd1 : ∀ r ∈ [(⟨outAt σ (2 * p), n⟩ : Region), ⟨outAt σ (2 * p + 1), n⟩], Region.Disjoint ⟨W σ, 800⟩ r := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      have hk : ∀ k < 4, Region.Disjoint ⟨W σ, 800⟩ ⟨outAt σ k, n⟩ := fun k hk => by
        have := work_out hp hk (d := 0) (m := 800) (by decide)
        rwa [BitVec.add_zero] at this
      rcases hr with rfl | rfl
      · exact hk _ k0
      · exact hk _ k1
    have st₁ : St4 t₁.mem (W σ) F := st4_frame hst f₁ hd1
    have x21₁ : t₁.gpr .r21 = W σ := by rw [g₁ _ (by decide) (by decide), h21]
    have ho1 : oPair1 * p + 16 * j < 2 ^ 15 ∧ (oPair1 * p + 16 * j) % 4 = 0 := by
      unfold oPair1; omega_using [hp2, hj, hn]
    have ho2 : oPair1 * p + 16 * j + 8 < 2 ^ 15 ∧ (oPair1 * p + 16 * j + 8) % 4 = 0 := by
      unfold oPair1; omega_using [hp2, hj, hn]
    have ho3 : n + 32 + 8 * j < 2 ^ 15 ∧ (n + 32 + 8 * j) % 4 = 0 := by omega_using [hn8, hj8, hn]
    refine wp_ld (a := la (W σ) j (2 * p)) (by decide) ho1 (by rw [x21₁, ea])
      (by rw [r₁, w₁, la]; exact rw_work hp hw (by omega_using [hoff])) fun s₁ u₁ => ?_
    refine wp_ld (a := la (W σ) j (2 * p + 1)) (by decide) ho2 (by rw [u₁.other _ (by decide), x21₁, eb])
      (by rw [u₁.rd, u₁.wr, r₁, w₁, la]; exact rw_work hp hw (by omega_using [hoff'])) fun s₂ u₂ => ?_
    have wrl : ∀ k < 4, InRegions s₂.wr (oaddr σ n k j) 8 := fun k hk => by
      rw [u₂.wr, u₁.wr, w₁]
      obtain ⟨R, hR, hc⟩ := wr_lane hp hw hk (d := n + 32 + 8 * j)
        (by have := hp.out_fit; simp only [str] at this ⊢; omega_using [this, hj8])
      exact ⟨R, hR, by rw [← laneP_word]; exact hc⟩
    refine wp_std (a := oaddr σ n (2 * p) j) n0r0 ho3
      (by rw [u₂.other _ n0', u₁.other _ n0, g₁ _ n0 n0', hptr _ k0, laneP_word]) (wrl _ k0) fun s₃ m₃ => ?_
    refine wp_std (a := oaddr σ n (2 * p + 1) j) n1r0 ho3
      (by rw [m₃.gpr, u₂.other _ n1', u₁.other _ n1, g₁ _ n1 n1', hptr _ k1, laneP_word])
      (by rw [m₃.wr]; exact wrl _ k1) fun s₄ m₄ => wp_nil ?_
    have v9 : s₂.gpr .r9 = (F (2 * p))[j]! := by
      rw [u₂.other _ (by decide), u₁.gpr, st₁ j (by omega_using [hj, hn]) _ k0]
    have v10 : s₂.gpr .r10 = (F (2 * p + 1))[j]! := by
      rw [u₂.gpr, u₁.mem, st₁ j (by omega_using [hj, hn]) _ k1]
    have mm : s₄.mem = (t₁.mem.writeW (oaddr σ n (2 * p) j) (F (2 * p))[j]!).writeW (oaddr σ n (2 * p + 1) j)
        (F (2 * p + 1))[j]! := by
      rw [m₄.mem, m₃.mem, m₃.gpr, v10, v9, u₂.mem, u₁.mem]
    refine ⟨fun g h9 h10 => by rw [m₄.gpr, m₃.gpr, u₂.other _ h10, u₁.other _ h9, g₁ _ h9 h10],
      by rw [m₄.rd, m₃.rd, u₂.rd, u₁.rd, r₁], by rw [m₄.wr, m₃.wr, u₂.wr, u₁.wr, w₁],
      by rw [m₄.sp, m₃.sp, u₂.sp, u₁.sp, p₁], fun i hi => ?_, fun i hi => ?_, ?_⟩
    · rw [mm, Mem.readW_writeW_sep (out_sep hp k0 k1 (by omega_using [hi, hj8]) hj8 (.inl (by omega_using [])))
        (by decide)]
      by_cases c : i < j
      · rw [Mem.readW_writeW_sep (out_sep hp k0 k0 (by omega_using [hi, hj8]) hj8 (.inr (by omega_using [c])))
          (by decide), o₁ i c]
      · obtain rfl : i = j := by omega_using [hi, c]
        rw [Mem.readW_writeW_self64]
    · rw [mm]
      by_cases c : i < j
      · rw [Mem.readW_writeW_sep (out_sep hp k1 k1 (by omega_using [hi, hj8]) hj8 (.inr (by omega_using [c])))
          (by decide), Mem.readW_writeW_sep (out_sep hp k1 k0 (by omega_using [hi, hj8]) hj8 (.inl (by omega_using [])))
          (by decide), o₁' i c]
      · obtain rfl : i = j := by omega_using [hi, c]
        rw [Mem.readW_writeW_self64]
    · rw [mm]
      exact (f₁.writeW (List.mem_cons_self ..) _ (out_contains hp hn hj8)).writeW
        (List.mem_cons_of_mem _ (List.mem_singleton_self _)) _ (out_contains hp hn hj8)

/-! ## The registers restored -/

theorem restore_eq : restore = ([.load .d .r0 .r21 oLr, .mtlr .r0] : List Instr) ++
    (((List.range 8).map fun i => .load .d (sreg (i + 1)) .r21 (oSave + 8 * (i + 1))) ++
    ([.load .d .r21 .r21 oSave] : List Instr)) := rfl

theorem sreg_ne : ∀ i < 8, sreg (i + 1) ≠ .r21 := by decide

theorem sreg_inj : ∀ i < 9, ∀ j < 9, sreg i = sreg j → i = j := by decide

theorem restores_ok (hp : Thash4Pre shakeFam n σ) : ∀ j ≤ 8, ∀ t : State, t.gpr .r21 = W σ → t.wr = σ.wr →
    (∀ i < 9, t.mem.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i)) 64 = σ.gpr (sreg i)) →
    WP isa (.block ((List.range j).map fun i => .load .d (sreg (i + 1)) .r21 (oSave + 8 * (i + 1)))) t fun t' =>
      (∀ i < j, t'.gpr (sreg (i + 1)) = σ.gpr (sreg (i + 1))) ∧
      (∀ g, (∀ i < j, g ≠ sreg (i + 1)) → t'.gpr g = t.gpr g) ∧
      t'.mem = t.mem ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧ t'.sp = t.sp ∧ t'.lr = t.lr := by
  intro j
  induction j with
  | zero => intro _ t _ _ _; exact wp_nil ⟨fun i hi => absurd hi (by omega_using []), fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ j ih =>
    intro hj t h21 hw hs
    rw [List.range_succ, List.map_append]
    refine WP.block_append (WP.mono (ih (by omega_using [hj]) t h21 hw hs) fun t₁ ⟨a₁, g₁, m₁, r₁, w₁, p₁, l₁⟩ => ?_)
    have x21 : t₁.gpr .r21 = W σ := by
      rw [g₁ _ fun i hi e => sreg_ne i (by omega_using [hi, hj]) e.symm, h21]
    refine wp_ldL (a := W σ + BitVec.ofNat 64 (oSave + 8 * (j + 1))) (by decide)
      ⟨by simp only [oSave]; omega_using [hj], by simp only [oSave]; omega_using []⟩ (by rw [x21])
      (by rw [r₁, w₁]; exact rw_work hp hw (by simp only [oSave]; omega_using [hj])) fun t₂ u₂ lr₂ =>
        wp_nil ⟨fun i hi => ?_, fun g hg => ?_, by rw [u₂.mem, m₁], by rw [u₂.rd, r₁], by rw [u₂.wr, w₁],
          by rw [u₂.sp, p₁], by rw [lr₂, l₁]⟩
    · by_cases c : i < j
      · rw [u₂.other _ fun e => by have := sreg_inj _ (by omega_using [hi, hj]) _ (by omega_using [hj]) e; omega_using [this, c],
          a₁ i c]
      · obtain rfl : i = j := by omega_using [hi, c]
        rw [u₂.gpr, m₁, hs _ (by omega_using [hj])]
    · rw [u₂.other _ (hg j (by omega_using [])), g₁ _ fun i hi => hg i (by omega_using [hi])]

/-! ## Correctness -/

theorem word_out_disj (hp : Thash4Pre shakeFam n σ) {k k' i : Nat} (hk : k < 4) (hk' : k' < 4) (hne : k ≠ k')
    (hi : 8 * i + 8 ≤ n) : Region.Disjoint ⟨oaddr σ n k i, 8⟩ ⟨outAt σ k', n⟩ := by
  obtain ⟨a1, a2⟩ := out_off hp hk hi
  have hf := hp.out_fit
  have h2 := kstr_le (σ := σ) hk'
  rw [outAt_eq hp]
  simp only [str] at a1 a2
  refine Offset.disjoint _ ?_ (by simp only [str]; omega_using [a1, a2]) (by simp only [str] at hf h2 ⊢; omega_using [hf, h2, a2])
  rcases Nat.lt_or_gt_of_ne hne with c | c
  · have := Nat.mul_le_mul_right (str σ) (show k + 1 ≤ k' by omega_using [c])
    rw [Nat.succ_mul] at this; simp only [str] at hf this ⊢; omega_using [this, hf, hi]
  · have := Nat.mul_le_mul_right (str σ) (show k' + 1 ≤ k by omega_using [c])
    rw [Nat.succ_mul] at this; simp only [str] at hf this ⊢; omega_using [this, hf, hi]

theorem outW_frame (hp : Thash4Pre shakeFam n σ) {F : Nat → KState} {m m' : Mem} {k : Nat} (hk : k < 4) {j : Nat}
    (hj : 8 * j ≤ n) (h : OutW σ n F m k j) {ks : List Nat} (hks : ∀ k' ∈ ks, k' < 4 ∧ k' ≠ k)
    (hf : Frame (ks.map fun k' => (⟨outAt σ k', n⟩ : Region)) m m') : OutW σ n F m' k j := fun i hi => by
  rw [readW_frame hf fun r hr => by
    obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hr
    exact word_out_disj hp hk (hks k' hk').1 (hks k' hk').2.symm (by omega_using [hi, hj])]
  exact h i hi

theorem bytes_out (hp : Thash4Pre shakeFam n σ) (hn : n ≤ 32) {F : Nat → KState} {m : Mem} {k : Nat}
    (h : OutW σ n F m k (n / 8)) (hn8 : n % 8 = 0) (M : List Byte) (hF : F k = finalState M) :
    bytesAt m (outAt σ k) n = Spec.Sha3.shake256 M n := by
  refine Proof.SlhDsa.shake256_ext (by omega_using [hn]) (by simp [bytesAt]) fun j hj => ?_
  simp only [bytesAt, List.getElem_map, List.getElem_range]
  rw [show j = 8 * (j / 8) + j % 8 by omega_using [], ← addOf, outAt_word hp, byte_readW m _ (j := j % 8) (by omega_using []),
    h _ (by omega_using [hj, hn8]), hF]
  simp only [byteOf]
  rw [show (8 * (j / 8) + j % 8) / 8 = j / 8 by omega_using [], show (8 * (j / 8) + j % 8) % 8 = j % 8 by omega_using []]

/-- The work is not an output, after a write of two of them. -/
theorem readW_outs (hp : Thash4Pre shakeFam n σ) {d : Nat} (hd : d + 8 ≤ 1024) {m m' : Mem}
    (h : Frame [⟨outAt σ 0, n⟩, ⟨outAt σ 1, n⟩] m m' ∨ Frame [⟨outAt σ 2, n⟩, ⟨outAt σ 3, n⟩] m m') :
    m'.readW (W σ + BitVec.ofNat 64 d) 64 = m.readW (W σ + BitVec.ofNat 64 d) 64 := by
  rcases h with h | h
  · exact readW_frame h fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact work_out hp (by decide) hd
      · exact work_out hp (by decide) hd
  · exact readW_frame h fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact work_out hp (by decide) hd
      · exact work_out hp (by decide) hd

theorem final_eq (n : Nat) : extract n ++ restore =
    extractPair n 0 ++ (extractPair n 1 ++ (([.load .d .r0 .r21 oLr, .mtlr .r0] : List Instr) ++
    (((List.range 8).map fun i => .load .d (sreg (i + 1)) .r21 (oSave + 8 * (i + 1))) ++
    ([.load .d .r21 .r21 oSave] : List Instr)))) := by
  rw [extract, restore_eq, List.append_assoc]

theorem correct (hp : Thash4Pre shakeFam n σ) (hn : n ≤ 32) (hn8 : n % 8 = 0) :
    WP isa (thash4 n) σ fun s' => abiPreserved σ s' ∧ (thash4Contract shakeFam n).post σ s' := by
  unfold thash4
  refine WP.seq (WP.mono (pro_ok hp) fun s₁ h₁ => WP.seq (WP.mono (loop_ok hp h₁) fun s₂ h₂ =>
    WP.seq (WP.mono (pad_ok hp h₂) fun s₃ h₃ => WP.seq ?_)))
  refine WP.mono (perm_ok hp h₃.wr h₃.wreg h₃.st) fun s₄ ⟨l₄, f₄, r₄, w₄, p₄, g₄⟩ => ?_
  rw [final_eq]
  have ptr₄ : ∀ k < 4, s₄.gpr (lanePtr k) = laneP σ k := fun k hk => by
    rw [g₄ _ (lanePtr_ne hk).2.2.2.2.2.2.2.2.2.2.2.2, h₃.ptr k hk]
  have x21₄ : s₄.gpr .r21 = W σ := by rw [g₄ _ (by decide), h₃.wreg]
  have wr₄ : s₄.wr = σ.wr := by rw [w₄, h₃.wr]
  refine WP.block_append (WP.mono (extractPair_ok hp hn hn8 (p := 0) (by decide) (n / 8) (Nat.le_refl _) s₄ x21₄
    ptr₄ wr₄ l₄) fun s₅ ⟨g₅, r₅, w₅, p₅, o₅, o₅', f₅⟩ => ?_)
  have g₅' : ∀ g, g ≠ .r9 → g ≠ .r10 → s₅.gpr g = s₄.gpr g := g₅
  have st₅ : St4 s₅.mem (W σ) fun k => keccakF (padded (msg σ k)) := by
    refine st4_frame l₄ f₅ fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · have := work_out hp (k := 0) (by decide) (d := 0) (m := 800) (by decide); rwa [BitVec.add_zero] at this
    · have := work_out hp (k := 1) (by decide) (d := 0) (m := 800) (by decide); rwa [BitVec.add_zero] at this
  refine WP.block_append (WP.mono (extractPair_ok hp hn hn8 (p := 1) (by decide) (n / 8) (Nat.le_refl _) s₅
    (by rw [g₅' _ (by decide) (by decide), x21₄])
    (fun k hk => by obtain ⟨h9, h10, -⟩ := lanePtr_ne hk; rw [g₅' _ h9 h10, ptr₄ k hk]) (by rw [w₅, wr₄]) st₅)
    fun s₆ ⟨g₆, r₆, w₆, p₆, o₆, o₆', f₆⟩ => ?_)
  have g₆' : ∀ g, g ≠ .r9 → g ≠ .r10 → s₆.gpr g = s₅.gpr g := g₆
  have rd6 : ∀ {d : Nat}, d + 8 ≤ 1024 → s₆.mem.readW (W σ + BitVec.ofNat 64 d) 64 =
      s₄.mem.readW (W σ + BitVec.ofNat 64 d) 64 := fun hd => by
    rw [readW_outs hp hd (.inr f₆), readW_outs hp hd (.inl f₅)]
  have sv₆ : ∀ i < 9, s₆.mem.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i)) 64 = σ.gpr (sreg i) := fun i hi => by
    rw [rd6 (by simp only [oSave]; omega_using [hi])]
    exact sv_frame hp f₄ h₃.sv (sreg i, oSave + 8 * i) (by rw [saved_eq]; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  have slr₆ : s₆.mem.readW (W σ + BitVec.ofNat 64 oLr) 64 = σ.lr := by
    rw [rd6 (by decide)]; exact slr_frame hp f₄ h₃.slr
  have x21₆ : s₆.gpr .r21 = W σ := by rw [g₆' _ (by decide) (by decide), g₅' _ (by decide) (by decide), x21₄]
  have wr₆ : s₆.wr = σ.wr := by rw [w₆, w₅, wr₄]
  refine WP.block_append (wp_ldL (a := W σ + BitVec.ofNat 64 oLr) (by decide) (by decide) (by rw [x21₆])
    (rw_work hp wr₆ (d := oLr) (k := 8) (by decide)) fun s₇ u₇ _ => wp_mtlr fun s₈ e₁ e₂ e₃ e₄ e₅ e₆ => wp_nil ?_)
  have lr₈ : s₈.lr = σ.lr := by rw [e₆, u₇.gpr, slr₆]
  refine WP.block_append (WP.mono (restores_ok hp 8 (Nat.le_refl _) s₈ (by rw [e₁, u₇.other _ (by decide), x21₆])
    (by rw [e₄, u₇.wr, wr₆]) (by rw [e₂, u₇.mem]; exact sv₆)) fun s₉ ⟨a₉, k₉, m₉, r₉, w₉, p₉, l₉⟩ => ?_)
  refine wp_ldL (a := W σ + BitVec.ofNat 64 oSave) (by decide) (by decide)
    (by rw [k₉ _ fun i hi e => sreg_ne i hi e.symm, e₁, u₇.other _ (by decide), x21₆])
    (by rw [r₉, w₉, e₃, e₄, u₇.rd, u₇.wr, r₆, r₅, r₄, h₃.rd, wr₆]; exact rw_work hp rfl (d := oSave) (k := 8) (by decide))
    fun s₁₀ u₁₀ lr₁₀ => wp_nil ?_
  have hm : s₁₀.mem = s₆.mem := by rw [u₁₀.mem, m₉, e₂, u₇.mem]
  -- the registers
  have kg : ∀ g, g ≠ .r9 → g ≠ .r10 → g ≠ .r21 → g ≠ .r0 → (∀ i < 8, g ≠ sreg (i + 1)) → g ∈ preserved →
      s₁₀.gpr g = s₃.gpr g := fun g h9 h10 h21 h0 hs hv => by
    rw [u₁₀.other _ h21, k₉ _ hs, e₁, u₇.other _ h0, g₆' _ h9 h10, g₅' _ h9 h10, g₄ _ hv]
  have kk : ∀ r ∈ kept, s₁₀.gpr r = σ.gpr r := fun r hr => by
    have hs : ∀ i < 8, r ≠ sreg (i + 1) := fun i hi e => by
      subst e; revert hr; revert i; decide
    rw [kg _ (kept_ne hr (by decide)) (kept_ne hr (by decide)) (kept_ne hr (by decide)) (kept_ne hr (by decide))
      hs (kept_pres r hr), h₃.keep r hr]
  refine ⟨⟨fun r hr => ?_, by rw [u₁₀.sp, p₉, e₅, u₇.sp, p₆, p₅, p₄, h₃.sp], by rw [lr₁₀, l₉, lr₈]⟩, fun _ k hk => ?_, ?_⟩
  · simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · exact kk _ (by decide)
    · exact kk _ (by decide)
    · exact kk _ (by decide)
    · exact kk _ (by decide)
    · exact kk _ (by decide)
    · exact kk _ (by decide)
    · exact kk _ (by decide)
    · exact kk _ (by decide)
    · rw [u₁₀.gpr, m₉, e₂, u₇.mem]; exact sv₆ 0 (by decide)
    · rw [u₁₀.other _ (by decide)]; exact a₉ 0 (by decide)
    · rw [u₁₀.other _ (by decide)]; exact a₉ 1 (by decide)
    · rw [u₁₀.other _ (by decide)]; exact a₉ 2 (by decide)
    · rw [u₁₀.other _ (by decide)]; exact a₉ 3 (by decide)
    · rw [u₁₀.other _ (by decide)]; exact a₉ 4 (by decide)
    · rw [u₁₀.other _ (by decide)]; exact a₉ 5 (by decide)
    · rw [u₁₀.other _ (by decide)]; exact a₉ 6 (by decide)
    · rw [u₁₀.other _ (by decide)]; exact a₉ 7 (by decide)
    · exact kk _ (by decide)
    · exact kk _ (by decide)
  · rw [hm]
    have o01 : ∀ k < 2, OutW σ n (fun k => keccakF (padded (msg σ k))) s₆.mem k (n / 8) := fun k hk => by
      rcases (show k = 0 ∨ k = 1 by omega_using [hk]) with rfl | rfl
      · exact outW_frame hp (by decide) (by omega_using []) o₅ (ks := [2, 3]) (by decide) f₆
      · exact outW_frame hp (by decide) (by omega_using []) o₅' (ks := [2, 3]) (by decide) f₆
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega_using [hk]) with rfl | rfl | rfl | rfl
    · exact bytes_out hp hn (o01 0 (by decide)) hn8 _ rfl
    · exact bytes_out hp hn (o01 1 (by decide)) hn8 _ rfl
    · exact bytes_out hp hn o₆ hn8 _ rfl
    · exact bytes_out hp hn o₆' hn8 _ rfl
  · rw [hm]
    have sub : ∀ (rs : List Region), (∀ r ∈ rs, r ∈ thash4Changes n σ) → ∀ {m m'}, Frame rs m m' →
        Frame (thash4Changes n σ) m m' := fun rs h _ _ f => f.mono h
    have wkm : ∀ r ∈ wk σ, r ∈ thash4Changes n σ := fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact List.mem_append_right _ List.mem_cons_self
    refine (sub _ wkm h₃.frame).trans ((sub _ wkm (frame928 f₄)).trans ((sub _ ?_ f₅).trans (sub _ ?_ f₆)))
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact List.mem_append_left _ (out_mem (by decide))
      · exact List.mem_append_left _ (out_mem (by decide))
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact List.mem_append_left _ (out_mem (by decide))
      · exact List.mem_append_left _ (out_mem (by decide))

end VG.Proof.SlhDsa.PPC64LE.Thash4
