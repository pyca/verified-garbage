module

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Contracts
public import VerifiedGarbage.Proof.Framework.RISCV64.Steps
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Layout
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Framework.RISCV64.RegUpd
import VerifiedGarbage.Proof.Framework.RISCV64.ByteLoad
public import VerifiedGarbage.Proof.Framework.RISCV64.Words64
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.SlhDsa.Lemmas

/-!
# SLH-DSA on RISC-V: the blocks of the code, and what the proofs share

The RISC-V counterpart of AArch64's `Blocks.lean`, `TreeBase.lean` and
`TopShared.lean` (`Proof/SlhDsa/AArch64/`), in one module: what the
straight-line pieces of `Impl/SlhDsa/RISCV64/Layout.lean` do, as weakest
preconditions over the instruction rules of `Framework/RISCV64/Steps.lean`.
Each states the registers it may change (`Only`, or `Keep` when it writes
memory), the bytes it writes (`bytesAt`) and the ranges it writes in
(`Frame`):

* constants and addresses: `movV_ok`, `movOnes32_ok`, `lea_ok`, `mulN_ok`,
  `maskZero_ok`;
* fields of an address: `setField_ok`, `setFieldR_ok` (the value's four
  bytes, big-endian, `toByte`), both through `t0`;
* copies and zeroing: `copyWords_ok` (8-byte aligned, through `t6`),
  `copyWordsU_ok` (from any address, a byte at a time), `copyWordsUD_ok` (to
  any address), `zeroWords_ok`, `zeroBytesL_ok`;
* strings copied in and out a byte at a time in loops: `copyLoop_ok`,
  `copyIn_post` (to `scratch + o + 32c`), `copyOut_post` (from there);
* masked XORs and selections into a buffer at any address:
  `ldXorMaskedU_ok`, `ldSelMaskedU_ok` (a word), `xorWordsU_ok`,
  `selWordsU_ok` (the `n / 8` words of a node), with their posts `XorPost`
  and `SelPost`;
* saving and restoring registers: `saveRegsAt_ok`, `restoreRegsAt_ok`;
* parts of `scratch` (`in_scr`, `disj_scr`, …), bytes a frame keeps
  (`bytesAt_frame`), `Env` across a frame (`env_frame`), two runs each with
  its own invariant (`relSeq`, `relLoop`, `wpLoop`) and the taint analysis
  from some registers (`taintR`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.Blocks

open VG VG.RISCV64 VG.RISCV64.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64

/-! ## Registers a block may change -/

/-- `s'` is `s` but for the registers `rs`. -/
structure Only (rs : List Reg) (s s' : State) : Prop where
  gpr : ∀ r, r ∉ rs → s'.gpr r = s.gpr r
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp

/-- `s'` is `s` but for the registers `rs` and memory. -/
structure Keep (rs : List Reg) (s s' : State) : Prop where
  gpr : ∀ r, r ∉ rs → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp

namespace Only
theorem refl (rs : List Reg) (s : State) : Only rs s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
theorem trans {rs rs' : List Reg} {s₁ s₂ s₃ : State} (h₁ : Only rs s₁ s₂) (h₂ : Only rs' s₂ s₃) :
    Only (rs ++ rs') s₁ s₃ :=
  ⟨fun r h => by
      rw [List.mem_append, not_or] at h
      rw [h₂.gpr r h.2, h₁.gpr r h.1],
    by rw [h₂.mem, h₁.mem], by rw [h₂.rd, h₁.rd], by rw [h₂.wr, h₁.wr], by rw [h₂.sp, h₁.sp]⟩
theorem mono {rs rs' : List Reg} {s s' : State} (h : Only rs s s') (hs : ∀ r ∈ rs, r ∈ rs') :
    Only rs' s s' := ⟨fun r hr => h.gpr r fun h' => hr (hs r h'), h.mem, h.rd, h.wr, h.sp⟩
theorem get {rs : List Reg} {s s' : State} (h : Only rs s s') (r : Reg) (hr : r ∉ rs) :
    s'.gpr r = s.gpr r := h.gpr r hr
theorem keep {rs : List Reg} {s s' : State} (h : Only rs s s') : Keep rs s s' := ⟨h.gpr, h.rd, h.wr, h.sp⟩
end Only

namespace Keep
theorem refl (rs : List Reg) (s : State) : Keep rs s s := ⟨fun _ _ => rfl, rfl, rfl, rfl⟩
theorem trans {rs rs' : List Reg} {s₁ s₂ s₃ : State} (h₁ : Keep rs s₁ s₂) (h₂ : Keep rs' s₂ s₃) :
    Keep (rs ++ rs') s₁ s₃ :=
  ⟨fun r h => by
      rw [List.mem_append, not_or] at h
      rw [h₂.gpr r h.2, h₁.gpr r h.1],
    by rw [h₂.rd, h₁.rd], by rw [h₂.wr, h₁.wr], by rw [h₂.sp, h₁.sp]⟩
theorem mono {rs rs' : List Reg} {s s' : State} (h : Keep rs s s') (hs : ∀ r ∈ rs, r ∈ rs') :
    Keep rs' s s' := ⟨fun r hr => h.gpr r fun h' => hr (hs r h'), h.rd, h.wr, h.sp⟩
theorem get {rs : List Reg} {s s' : State} (h : Keep rs s s') (r : Reg) (hr : r ∉ rs) :
    s'.gpr r = s.gpr r := h.gpr r hr
end Keep

theorem upd_only {s s' : State} {d : Reg} {v : BitVec 64} (u : Upd s s' d v) : Only [d] s s' :=
  ⟨fun r h => u.other r (by simpa using h), u.mem, u.rd, u.wr, u.sp⟩

theorem mupd_keep {s s' : State} {m : Mem} (u : Mupd s s' m) : Keep [] s s' :=
  ⟨fun r _ => by rw [u.gpr], u.rd, u.wr, u.sp⟩

/-! ## Instructions `Steps` lacks -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem wp_and {d n m : Reg}
    (k : ∀ s', Upd s s' d (s.gpr n &&& s.gpr m) → WP isa (.block is) s' Q) :
    WP isa (.block (.logic .and d n m :: is)) s Q :=
  WP.cons exec_logic (k _ (Upd.write _ _ _))

/-- `li d, -1`. -/
theorem wp_li_m1 {d : Reg} (k : ∀ s', Upd s s' d (BitVec.allOnes 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.li d (-1) :: is)) s Q :=
  WP.cons (exec_li (by decide)) (by
    have : BitVec.ofInt 64 (-1) = BitVec.allOnes 64 := by decide
    rw [this]; exact k _ (Upd.write _ _ _))

end

/-! ## Ranges and bytes of memory -/

theorem contains_sub {r : Region} {a : Addr} {n k m : Nat} (h : r.Contains a n) (hk : k + m ≤ n) :
    r.Contains (a + BitVec.ofNat 64 k) m := by
  simp only [Region.Contains] at h ⊢
  rw [show a + BitVec.ofNat 64 k - r.base = (a - r.base) + BitVec.ofNat 64 k by bv_omega, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  have e := Nat.mod_le ((a - r.base).toNat + k % 2 ^ 64) (2 ^ 64)
  have e' := Nat.mod_le k (2 ^ 64)
  omega_using [h, hk, e, e']

theorem InRegions.sub {rs : List Region} {a : Addr} {n k m : Nat} (h : InRegions rs a n) (hk : k + m ≤ n) :
    InRegions rs (a + BitVec.ofNat 64 k) m := by
  obtain ⟨r, hr, hc⟩ := h
  exact ⟨r, hr, contains_sub hc hk⟩

theorem InRegions.rdwr {rd wr : List Region} {a : Addr} {n : Nat} (h : InRegions wr a n) :
    InRegions (rd ++ wr) a n := by
  obtain ⟨r, hr, hc⟩ := h
  exact ⟨r, List.mem_append_right _ hr, hc⟩

theorem addr_add (p : Addr) (a b : Nat) : p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem ofNat_of_toNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  subst h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

theorem bytesAt_length (m : Mem) (a : Addr) (n : Nat) : (bytesAt m a n).length = n := by
  simp [bytesAt]

theorem bytesAt_ext {m m' : Mem} {a a' : Addr} {n : Nat}
    (h : ∀ i < n, m' (a' + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i)) : bytesAt m' a' n = bytesAt m a n := by
  simp only [bytesAt]
  exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem bytesAt_getD (m : Mem) (a : Addr) {n i : Nat} (hi : i < n) :
    (bytesAt m a n).getD i 0 = m (a + BitVec.ofNat 64 i) := by
  simp [bytesAt, List.getD_eq_getElem?_getD, hi]

/-- The `n` bytes at `a` are `L` if each is. -/
theorem bytesAt_eq_of {m : Mem} {a : Addr} {n : Nat} {L : List Byte} (hl : L.length = n)
    (h : ∀ i < n, m (a + BitVec.ofNat 64 i) = L.getD i 0) : bytesAt m a n = L := by
  apply List.ext_getElem (by simp [bytesAt, hl])
  intro i h₁ h₂
  simp only [bytesAt, List.length_map, List.length_range] at h₁
  simp only [bytesAt, List.getElem_map, List.getElem_range]
  rw [h i h₁, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some]

/-- Bytes a frame does not meet are unchanged. -/
theorem bytesAt_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {a : Addr} {n : Nat}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨a, n⟩ r) (hn : n ≤ 2 ^ 64) : bytesAt m' a n = bytesAt m a n :=
  bytesAt_ext fun _ hi => hf.bytes (R := ⟨a, n⟩) hd hn hi

/-- A doubleword a frame does not meet is unchanged. -/
theorem readW_frame {m m' : Mem} {rs : List Region} (hf : Frame rs m m') {a : Addr}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨a, 8⟩ r) : m'.readW a 64 = m.readW a 64 := by
  simp only [Mem.readW]
  rw [hf.read (r := ⟨a, 8⟩) (by simp [Region.Contains]) hd (by decide)]

/-- A byte a frame does not meet is unchanged. -/
theorem byte_frame {m m' : Mem} {rs : List Region} (hf : Frame rs m m') {a : Addr}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨a, 1⟩ r) : m' a = m a :=
  hf _ fun r hr => hd r hr _ (by simp [Region.Contains])

/-- Byte `j` of a write of `k` bytes. -/
theorem write_byte (m : Mem) (a : Addr) {k j : Nat} (v : BitVec (8 * k)) (hj : j < k) (hk : k < 2 ^ 64) :
    m.write a k v (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
  simp only [Mem.write, Mem.sub_ofNat_toNat a (show j < 2 ^ 64 by omega_using [hj, hk]), hj, ite_true]

theorem frame_write (m : Mem) (a : Addr) {k : Nat} (v : BitVec (8 * k)) : Frame [⟨a, k⟩] m (m.write a k v) :=
  (Frame.refl _ _).write (List.mem_singleton_self _) _ (by
    simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; omega_arith)

theorem frame_writeW (m : Mem) (a : Addr) {w : Nat} (v : BitVec w) : Frame [⟨a, w / 8⟩] m (m.writeW a v) :=
  frame_write m a _

theorem frame_writeW64 (m : Mem) (a : Addr) (x : BitVec 64) : Frame [⟨a, 8⟩] m (m.writeW a x) :=
  frame_write m a _

theorem frame_writeW32 (m : Mem) (a : Addr) (x : BitVec 32) : Frame [⟨a, 4⟩] m (m.writeW a x) :=
  frame_write m a _

/-- Byte `j < 8` of the doubleword at `a`. -/
theorem byte_readW64 (m : Mem) (a : Addr) {j : Nat} (hj : j < 8) :
    (m.readW a 64).extractLsb' (8 * j) 8 = m (a + BitVec.ofNat 64 j) := by
  rw [← Mem.extractLsb'_read m a (n := 8) hj]
  simp only [Mem.readW]
  rfl

/-- Byte `j < 8` of a doubleword written. -/
theorem writeW64_in (m : Mem) (a : Addr) (v : BitVec 64) {j : Nat} (hj : j < 8) :
    (m.writeW a v) (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
  rw [← byte_readW64 (m.writeW a v) a hj, Mem.readW_writeW_self64]

/-- The four bytes of a 32-bit write. -/
theorem bytesAt_writeW32 (m : Mem) (a : Addr) (x : BitVec 32) :
    bytesAt (m.writeW a x) a 4 = (List.range 4).map fun j => x.extractLsb' (8 * j) 8 := by
  simp only [bytesAt]
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.mp hj
  simp only [Mem.writeW]
  rw [write_byte _ _ _ hj' (by decide)]
  congr 1

/-- Where `p + j` is in a window of `n` bytes at `p + o`. -/
theorem off_window (p : Addr) {j o n : Nat} (hb : o + n ≤ 2 ^ 64) (hj : j < 2 ^ 64) :
    ((p + BitVec.ofNat 64 j) - (p + BitVec.ofNat 64 o)).toNat < n ↔ o ≤ j ∧ j < o + n := by
  rw [Offset.lt_iff _ _ hb, Mem.sub_ofNat_toNat _ hj]

/-- A byte outside a write of eight. -/
theorem writeW64_out (m : Mem) (p : Addr) {o j : Nat} (v : BitVec 64) (hj : j < o ∨ o + 8 ≤ j)
    (hb : o + 8 ≤ 2 ^ 64) (hj' : j < 2 ^ 64) :
    (m.writeW (p + BitVec.ofNat 64 o) v) (p + BitVec.ofNat 64 j) = m (p + BitVec.ofNat 64 j) := by
  simp only [Mem.writeW]
  exact Mem.write_apply (by rw [off_window p hb hj']; omega_using [hj])

/-! ## `scratch` -/

theorem scr0 (S : Addr) : S = S + BitVec.ofNat 64 0 := (BitVec.add_zero S).symm

theorem at_add (S : Addr) (a i : Nat) : at' S a + BitVec.ofNat 64 i = at' S (a + i) := by
  rw [at', at', BitVec.add_assoc, ← BitVec.ofNat_add]

/-- `(S + o).toNat`, with no wrap. -/
theorem toNat_at {S : Addr} {o : Nat} (h : S.toNat + o < 2 ^ 64) : (at' S o).toNat = S.toNat + o := by
  rw [at', BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [h]),
    Nat.mod_eq_of_lt (by omega_using [h])]

/-- `S + o` is 8-byte aligned for an aligned `S` with no wrap, and `o` a
multiple of 8. -/
theorem al_at {S : Addr} {o : Nat} (hS : S.toNat % 8 = 0) (h : S.toNat + o < 2 ^ 64) (ho : o % 8 = 0) :
    (at' S o).toNat % 8 = 0 := by
  rw [toNat_at h]; omega_using [hS, ho]

/-- `S + o` is 4-byte aligned. -/
theorem al4_at {S : Addr} {o : Nat} (hS : S.toNat % 8 = 0) (h : S.toNat + o < 2 ^ 64) (ho : o % 4 = 0) :
    (at' S o).toNat % 4 = 0 := by
  rw [toNat_at h]; omega_using [hS, ho]

/-- A part of `scratch` is in it. -/
theorem sub_scr (S : Addr) {o l : Nat} (h : o + l ≤ 65536) : Region.Sub ⟨at' S o, l⟩ ⟨S, 65536⟩ :=
  Offset.sub_base S h

/-- Parts of `scratch` that do not overlap. -/
theorem disj_scr (S : Addr) {o l o' l' : Nat} (h : o + l ≤ o' ∨ o' + l' ≤ o) (h₁ : o + l ≤ 65536)
    (h₂ : o' + l' ≤ 65536) : Region.Disjoint ⟨at' S o, l⟩ ⟨at' S o', l'⟩ :=
  Offset.disjoint S h (by omega_using [h₁]) (by omega_using [h₂])

/-- `scratch` as a writable region. -/
theorem in_scr {wr : List Region} {S : Addr} (h : ⟨S, 65536⟩ ∈ wr) {o n : Nat} (ho : o + n ≤ 65536) :
    InRegions wr (S + BitVec.ofNat 64 o) n :=
  ⟨_, h, Offset.contains_base _ ho (by omega_using [ho])⟩

/-- `scratch` as a readable region. -/
theorem in_scr' {rd wr : List Region} {S : Addr} (h : ⟨S, 65536⟩ ∈ wr) {o n : Nat} (ho : o + n ≤ 65536) :
    InRegions (rd ++ wr) (S + BitVec.ofNat 64 o) n := InRegions.rdwr (in_scr h ho)

section
variable {p : Params}

/-- `scratch` is writable under the regions of a contract. -/
theorem regions_scr {s : State} {S : Addr} {rd : List Region} {out : Region} (h : Regions s S rd out) :
    (⟨S, 65536⟩ : Region) ∈ s.wr := by
  rw [h.wr_eq]; exact List.mem_cons_self

theorem regions_out {s : State} {S : Addr} {rd : List Region} {out : Region} (h : Regions s S rd out) :
    out ∈ s.wr := by
  rw [h.wr_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self

/-! ## `Env` -/

theorem laneA_eq (k : Nat) : Layout.laneA k = 1024 + 128 * k := rfl
theorem laneB_eq (k : Nat) : Layout.laneB k = 3488 + 2208 * k := rfl
theorem oN_eq : Layout.oN = 12320 := rfl
theorem oW_eq : Layout.oW = 2048 := rfl
theorem oMid_eq : Impl.SlhDsa.RISCV64.Thash4Sha2.oMid = 1408 := rfl

/-- The parts of `scratch` `Env` reads: each lane's `PK.seed` and `a16`
(`n + 16` bytes from its start), and the hash value `thash` needs at
`oW + oMid` (32 bytes). -/
def EnvRange (p : Params) (o l : Nat) : Prop :=
  (∃ k < 4, o = Layout.laneA k ∧ l = p.n + 16) ∨ (∃ k < 4, o = Layout.laneB k ∧ l = p.n + 16) ∨
    (o = Layout.oW + Impl.SlhDsa.RISCV64.Thash4Sha2.oMid ∧ l = 32)

/-- `Env` across a frame whose regions miss what it reads. -/
theorem env_frame (hn32 : p.n ≤ 32) {m m' : Mem} {S : Addr} {pk a : List Byte} {rs : List Region}
    (he : Env p m S pk a) (hf : Frame rs m m')
    (hd : ∀ {o l : Nat}, EnvRange p o l → ∀ r ∈ rs, Region.Disjoint ⟨at' S o, l⟩ r) :
    Env p m' S pk a := by
  have hA : ∀ k < 4, ∀ o l, o + l ≤ p.n + 16 →
      bytesAt m' (at' S (Layout.laneA k + o)) l = bytesAt m (at' S (Layout.laneA k + o)) l := fun k hk o l h =>
    bytesAt_ext fun i hi => by
      rw [at_add, Nat.add_assoc]
      have := hf.bytes (R := ⟨at' S (Layout.laneA k), p.n + 16⟩) (hd (.inl ⟨k, hk, rfl, rfl⟩))
        (by show p.n + 16 ≤ 2 ^ 64; omega_using [hn32]) (i := o + i) (by show o + i < p.n + 16; omega_using [h, hi])
      rwa [at_add] at this
  have hB : ∀ k < 4, ∀ o l, o + l ≤ p.n + 16 →
      bytesAt m' (at' S (Layout.laneB k + o)) l = bytesAt m (at' S (Layout.laneB k + o)) l := fun k hk o l h =>
    bytesAt_ext fun i hi => by
      rw [at_add, Nat.add_assoc]
      have := hf.bytes (R := ⟨at' S (Layout.laneB k), p.n + 16⟩) (hd (.inr (.inl ⟨k, hk, rfl, rfl⟩)))
        (by show p.n + 16 ≤ 2 ^ 64; omega_using [hn32]) (i := o + i) (by show o + i < p.n + 16; omega_using [h, hi])
      rwa [at_add] at this
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, ?_⟩
  · rw [← he.seedA k hk, ← Nat.add_zero (Layout.laneA k), hA k hk 0 p.n (by omega_using [])]
  · rw [← he.seedB k hk, ← Nat.add_zero (Layout.laneB k), hB k hk 0 p.n (by omega_using [])]
  · rw [← he.adrsA k hk, hA k hk p.n 16 (by omega_using [])]
  · rw [← he.adrsB k hk, hB k hk p.n 16 (by omega_using [])]
  · refine (famOf p).ready_frame (fun i hi => ?_) he.ready
    rw [at_add]
    have := hf.bytes (R := ⟨at' S (Layout.oW + Impl.SlhDsa.RISCV64.Thash4Sha2.oMid), 32⟩)
      (hd (.inr (.inr ⟨rfl, rfl⟩))) (by show 32 ≤ 2 ^ 64; decide) (i := i) hi
    rwa [at_add, Nat.add_assoc] at this

/-- `Env` fixes `PK.seed` and `a16`. -/
theorem env_unique {m : Mem} {S : Addr} {pk pk' a a' : List Byte} (h : Env p m S pk a)
    (h' : Env p m S pk' a') : pk = pk' ∧ a = a' :=
  ⟨(h.seedA 0 (by decide)).symm.trans (h'.seedA 0 (by decide)),
    (h.adrsA 0 (by decide)).symm.trans (h'.adrsA 0 (by decide))⟩

theorem env_a16 {m : Mem} {S : Addr} {pk a : List Byte} (h : Env p m S pk a) : a.length = 16 := by
  rw [← h.adrsA 0 (by decide), bytesAt_length]

theorem env_pk {m : Mem} {S : Addr} {pk a : List Byte} (h : Env p m S pk a) : pk.length = p.n := by
  rw [← h.seedA 0 (by decide), bytesAt_length]

end

/-! ## Two runs, each with its own invariants -/

/-- `c₁` then `c₂`, from states each satisfying a predicate of its own. -/
theorem relSeq {A₁ A₂ B₁ B₂ : State → Prop} {c₁ c₂ : Prog isa} {Q : State → State → Prop}
    (hct : RelCT isa (fun a b => A₁ a ∧ A₂ b) c₁ fun _ _ => True)
    (h₁ : ∀ a, A₁ a → WP isa c₁ a B₁) (h₂ : ∀ b, A₂ b → WP isa c₁ b B₂)
    (hr : RelCT isa (fun a b => B₁ a ∧ B₂ b) c₂ Q) : RelCT isa (fun a b => A₁ a ∧ A₂ b) (.seq c₁ c₂) Q :=
  RelCT.seq (RelCT.mono (RelCT.wp hct fun a b h => ⟨h₁ a h.1, h₂ b h.2⟩) (fun _ _ h => h) fun _ _ h => h.2) hr

/-- A loop whose runs each keep an invariant of their own, at the same
measure, the condition after each pass being a function `cont` of it. -/
theorem relLoop {body : Prog isa} {c : Cond} {I₁ I₂ : Nat → State → Prop} {Q₁ Q₂ : State → Prop}
    (cont : Nat → Bool) (g : Nat → Nat)
    (hct : ∀ m, RelCT isa (fun a b => I₁ m a ∧ I₂ m b) body fun _ _ => True)
    (h₁ : ∀ m s, I₁ m s → WP isa body s fun s' => isa.eval c s' = some (cont m) ∧
      (cont m = false → Q₁ s') ∧ (cont m = true → g m < m ∧ I₁ (g m) s'))
    (h₂ : ∀ m s, I₂ m s → WP isa body s fun s' => isa.eval c s' = some (cont m) ∧
      (cont m = false → Q₂ s') ∧ (cont m = true → g m < m ∧ I₂ (g m) s'))
    (n : Nat) : RelCT isa (fun a b => I₁ n a ∧ I₂ n b) (.loop body c) fun a b => Q₁ a ∧ Q₂ b :=
  RelCT.loop (fun m a b => I₁ m a ∧ I₂ m b) (fun m => RelCT.mono
    (RelCT.wp (hct m) fun a b h => ⟨h₁ m a h.1, h₂ m b h.2⟩) (fun _ _ h => h)
    fun a b ⟨_, ha, hb⟩ => ⟨by rw [ha.1, hb.1], fun hf => by
      rw [ha.1, Option.some.injEq] at hf; exact ⟨ha.2.1 hf, hb.2.1 hf⟩, fun ht => by
      rw [ha.1, Option.some.injEq] at ht; exact ⟨g m, (ha.2.2 ht).1, (ha.2.2 ht).2, (hb.2.2 ht).2⟩⟩) n

/-- The loop of such a run. -/
theorem wpLoop {body : Prog isa} {c : Cond} {I : Nat → State → Prop} {Q : State → Prop}
    (cont : Nat → Bool) (g : Nat → Nat)
    (h : ∀ m s, I m s → WP isa body s fun s' => isa.eval c s' = some (cont m) ∧
      (cont m = false → Q s') ∧ (cont m = true → g m < m ∧ I (g m) s'))
    (n : Nat) {s : State} (hs : I n s) : WP isa (.loop body c) s Q :=
  WP.loop (M := isa) I (fun m s hI => WP.mono (h m s hI) fun s' ⟨he, hq, hi⟩ => by
    cases hc : cont m
    · exact .inl ⟨by rw [he, hc], hq hc⟩
    · exact .inr ⟨by rw [he, hc], g m, (hi hc).1, (hi hc).2⟩) n s hs

/-- Code the taint analysis proves constant time from the stack pointer and
the registers `rs`. -/
theorem taintR {P : State → State → Prop} {c : Prog isa} (rs : List Reg)
    (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ rs, x.gpr r = y.gpr r) {hc : VG.Taint.Hint taint.T}
    (h : (taint.check (Taint.ofRegs rs) c hc).isSome = true) : RelCT isa P c fun _ _ => True :=
  RelCT.taint (A := taint) (Taint.ofRegs rs)
    (fun x y hp => ⟨(hr x y hp).1, fun r hm => (hr x y hp).2 r (Taint.mem_ofRegs.mp hm)⟩) h

/-- Blocks over `List.range`, one at a time. -/
theorem wp_range_flatMap {f : Nat → List Instr} {P : Nat → State → Prop} :
    ∀ (K : Nat) {s : State}, P 0 s → (∀ j < K, ∀ t, P j t → WP isa (.block (f j)) t (P (j + 1))) →
      WP isa (.block ((List.range K).flatMap f)) s (P K)
  | 0, _, h0, _ => WP.block_nil h0
  | K + 1, _, h0, hs => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact WP.block_append (WP.mono (wp_range_flatMap K h0 fun j hj => hs j (by omega_using [hj]))
      fun t ht => hs K (by omega_using []) t ht)

/-! ## Constants and addresses -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- A positive 32-bit constant below `2³¹`, sign-extended. -/
theorem sext32_ofNat {v : Nat} (hv : v < 2 ^ 31) : sext32 (BitVec.ofNat 32 v) = BitVec.ofNat 64 v := by
  have hmsb : (BitVec.ofNat 32 v).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hv])]
    simp only [decide_eq_false_iff_not, Nat.not_le]
    omega_using [hv]
  rw [sext32, BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega_using [hv]

theorem only_write (s : State) (d : Reg) (v : BitVec 64) : Only [d] s (s.write d v) := upd_only (Upd.write s d v)

/-- `movV d v`: `d ← v`, for `v < 2³¹`. -/
theorem movV_ok {d : Reg} {v : Nat} (hv : v < 2 ^ 31)
    (k : ∀ s', Only [d] s s' → s'.gpr d = BitVec.ofNat 64 v → WP isa (.block is) s' Q) :
    WP isa (.block (movV d v ++ is)) s Q := by
  unfold movV
  split
  · rename_i h
    simp only [List.cons_append, List.nil_append]
    exact wp_li h fun s' u => k s' (upd_only u) u.gpr
  · rw [WP.block_append_iff]
    refine WP.mono (ByteLoad.li32_ok (s := s) (d := d) _) fun s' e => ?_
    subst e
    exact k _ (only_write _ _ _) (by rw [RegUpd.gpr_write_self, sext32_ofNat hv])

/-- `movOnes32 d`: `d ← 2³² - 1`. -/
theorem movOnes32_ok {d : Reg}
    (k : ∀ s', Only [d] s s' → s'.gpr d = BitVec.ofNat 64 (2 ^ 32 - 1) → WP isa (.block is) s' Q) :
    WP isa (.block (movOnes32 d ++ is)) s Q := by
  simp only [movOnes32, List.cons_append, List.nil_append]
  refine wp_li_m1 fun s₁ u₁ => wp_srl (by decide) fun s₂ u₂ => k s₂ (((upd_only u₁).trans (upd_only u₂)).mono
    (by simp)) ?_
  rw [u₂.gpr, u₁.gpr]; decide

/-- `lea d b off`: `d ← b + off` (`d ≠ b` if `off ≥ 2048`), for `off < 2³¹`. -/
theorem lea_ok {d b : Reg} {off : Nat} (hd : off < 2048 ∨ d ≠ b) (hoff : off < 2 ^ 31)
    (k : ∀ s', Only [d] s s' → s'.gpr d = s.gpr b + BitVec.ofNat 64 off → WP isa (.block is) s' Q) :
    WP isa (.block (lea d b off ++ is)) s Q := by
  unfold lea
  split
  · rename_i h
    simp only [List.cons_append, List.nil_append]
    exact wp_addi h fun s' u => k s' (upd_only u) u.gpr
  · rename_i h
    have hdb : d ≠ b := hd.resolve_left h
    rw [List.append_assoc]
    refine movV_ok hoff fun s₁ h₁ e₁ => ?_
    simp only [List.cons_append, List.nil_append]
    refine wp_add fun s₂ u₂ => k s₂ ((h₁.trans (upd_only u₂)).mono (by simp)) ?_
    rw [u₂.gpr, h₁.get b (by simpa using hdb.symm), e₁]

/-- `mulN n r tmp`: `r ← r·n`, for `n` 16, 24 or 32 and `tmp ≠ r`. -/
theorem mulN_ok {n : Nat} (hn : n = 16 ∨ n = 24 ∨ n = 32) {r tmp : Reg} (hrt : r ≠ tmp)
    (k : ∀ s', Only [r, tmp] s s' → s'.gpr r = s.gpr r * BitVec.ofNat 64 n → WP isa (.block is) s' Q) :
    WP isa (.block (mulN n r tmp ++ is)) s Q := by
  rcases hn with rfl | rfl | rfl
  · simp only [mulN, show (16 : Nat) ≠ 24 by decide, ite_false, ite_true, List.cons_append, List.nil_append]
    refine wp_sll (by decide) fun s₁ u₁ => k s₁ ((upd_only u₁).mono (by simp)) ?_
    rw [u₁.gpr, BitVec.shiftLeft_eq_mul_twoPow]; rfl
  · simp only [mulN, ite_true, List.cons_append, List.nil_append]
    refine wp_sll (by decide) fun s₁ u₁ => wp_sll (by decide) fun s₂ u₂ => wp_add fun s₃ u₃ =>
      k s₃ (((upd_only u₁).trans ((upd_only u₂).trans (upd_only u₃))).mono (by simp)) ?_
    rw [u₃.gpr, u₂.gpr, u₂.other tmp hrt.symm, u₁.gpr, u₁.other r hrt,
      BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow, ← BitVec.mul_add]; rfl
  · simp only [mulN, show (32 : Nat) ≠ 24 by decide, show (32 : Nat) ≠ 16 by decide, ite_false,
      List.cons_append, List.nil_append]
    refine wp_sll (by decide) fun s₁ u₁ => k s₁ ((upd_only u₁).mono (by simp)) ?_
    rw [u₁.gpr, BitVec.shiftLeft_eq_mul_twoPow]; rfl

/-- `-((x - 1) ≫ 63)`: all ones if `x` is 0, and 0 if it is positive and below `2⁶³`. -/
theorem mask_zero {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (0 : BitVec 64) - ((x + BitVec.ofInt 64 (-1)) >>> 63) = if x = 0 then BitVec.allOnes 64 else 0 := by
  by_cases h : x = 0
  · subst h; decide
  · simp only [h, ↓reduceIte]
    have h1 : (x + BitVec.ofInt 64 (-1)) >>> 63 = 0 := by
      apply BitVec.eq_of_toNat_eq
      have : x.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, Nat.shiftRight_eq_div_pow,
        show (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 from rfl]
      show _ = 0
      omega_using [hx, this]
    rw [h1]; decide

/-- `maskZero r tmp`: `r ← -1` if `r` was 0, else 0 (for `r < 2⁶³`). -/
theorem maskZero_ok {r tmp : Reg} (hrt : r ≠ tmp) (hr : (s.gpr r).toNat < 2 ^ 63)
    (k : ∀ s', Only [r, tmp] s s' → s'.gpr r = (if s.gpr r = 0 then BitVec.allOnes 64 else 0) →
      WP isa (.block is) s' Q) :
    WP isa (.block (maskZero r tmp ++ is)) s Q := by
  simp only [maskZero, List.cons_append, List.nil_append]
  refine WP.cons (exec_addi (by decide)) ?_
  refine wp_srl (by decide) fun s₂ u₂ => wp_li (imm := 0) (by decide) fun s₃ u₃ => wp_sub fun s₄ u₄ =>
    k s₄ (((upd_only (Upd.write s r _)).trans ((upd_only u₂).trans ((upd_only u₃).trans (upd_only u₄)))).mono (by simp)) ?_
  rw [u₄.gpr, u₃.gpr, u₃.other r hrt, u₂.gpr, RegUpd.gpr_write_self, ← mask_zero hr]; rfl

end

/-! ## Loads and stores, as `Only` and `Keep` -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- A sum's alignment to 8 survives the wrap. -/
theorem al8_add {a : Addr} (ha : a.toNat % 8 = 0) (i : Nat) : (a + BitVec.ofNat 64 (8 * i)).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega_using [ha]

/-- `ld t, off(n)`. -/
theorem wp_ldo {t n : Reg} {off : Nat} {a : Addr} (ho : off < 2048)
    (ha : s.gpr n + BitVec.ofNat 64 off = a) (hal : a.toNat % 8 = 0) (hin : InRegions (s.rd ++ s.wr) a 8)
    (k : ∀ s', Only [t] s s' → s'.gpr t = s.mem.readW a 64 → WP isa (.block is) s' Q) :
    WP isa (.block (.load .d t n off :: is)) s Q :=
  wp_ld ho ha hal hin fun s' u => k s' (upd_only u) u.gpr

/-- `sd t, off(n)`. -/
theorem wp_sdo {t n : Reg} {off : Nat} {a : Addr} (ho : off < 2048)
    (ha : s.gpr n + BitVec.ofNat 64 off = a) (hal : a.toNat % 8 = 0) (hout : InRegions s.wr a 8)
    (k : ∀ s', Keep [] s s' → s'.mem = s.mem.writeW a (s.gpr t) → WP isa (.block is) s' Q) :
    WP isa (.block (.store .d t n off :: is)) s Q :=
  wp_sd ho ha hal hout fun s' u => k s' (mupd_keep u) u.mem

end

/-! ## Fields of an address -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- What a store of a field (as `setField` and `setFieldR` make it) does:
`t0` aside, the four bytes at `a` are the value's, big-endian. -/
structure FieldPost (s s' : State) (a : Addr) (v : Nat) : Prop where
  keep : Keep [.t0] s s'
  bytes : bytesAt s'.mem a 4 = Spec.SlhDsa.toByte v 4
  frame : Frame [⟨a, 4⟩] s.mem s'.mem

theorem toByte4_eq (x : BitVec 32) (v : Nat) (h : ∀ j < 4, (x.toNat / 2 ^ (8 * j)) % 256 = v / 256 ^ (3 - j) % 256) :
    ((List.range 4).map fun j => x.extractLsb' (8 * j) 8) = Spec.SlhDsa.toByte v 4 := by
  simp only [Spec.SlhDsa.toByte]
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.mp hj
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [show 4 - 1 - j = 3 - j by omega_using []]
  exact h j hj'

theorem bswap32_bytes (v : Nat) :
    ((List.range 4).map fun j => (BitVec.ofNat 32 (bswap32 v)).extractLsb' (8 * j) 8) = Spec.SlhDsa.toByte v 4 := by
  refine toByte4_eq _ _ fun j hj => ?_
  rw [BitVec.toNat_ofNat]
  simp only [bswap32]
  have b0 := Nat.mod_lt v (show 0 < 256 by decide)
  have b1 := Nat.mod_lt (v / 256) (show 0 < 256 by decide)
  have b2 := Nat.mod_lt (v / 65536) (show 0 < 256 by decide)
  have b3 := Nat.mod_lt (v / 16777216) (show 0 < 256 by decide)
  rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul, Nat.reducePow, Nat.reduceSub, Nat.pow_zero,
      Nat.div_one] <;>
  · generalize v % 256 = x0 at b0 ⊢
    generalize v / 256 % 256 = x1 at b1 ⊢
    generalize v / 65536 % 256 = x2 at b2 ⊢
    generalize v / 16777216 % 256 = x3 at b3 ⊢
    omega_using [b0, b1, b2, b3]

/-- `setField b d v`: the field at `b + d` (4-byte aligned) set to `v`
(below `2³²`), big-endian, through `t0`. -/
theorem setField_ok {b : Reg} (hb : b ≠ .t0) {d v : Nat} (hd : d < 2048)
    (hal : (s.gpr b + BitVec.ofNat 64 d).toNat % 4 = 0)
    (hin : InRegions s.wr (s.gpr b + BitVec.ofNat 64 d) 4)
    (k : ∀ s', FieldPost s s' (s.gpr b + BitVec.ofNat 64 d) v → WP isa (.block is) s' Q) :
    WP isa (.block (setField b d v ++ is)) s Q := by
  unfold setField
  rw [List.append_assoc]
  have fin : ∀ s₁, Only [.t0] s s₁ → (s₁.gpr .t0).setWidth 32 = BitVec.ofNat 32 (bswap32 v) →
      WP isa (.block ([.store .w .t0 b d] ++ is)) s₁ Q := fun s₁ o₁ e₁ => by
    simp only [List.cons_append, List.nil_append]
    refine wp_sw (a := s.gpr b + BitVec.ofNat 64 d) hd (by rw [o₁.get b (by simpa using hb)]) hal
      (by rw [o₁.wr]; exact hin) fun s₂ u₂ => k s₂ ⟨(o₁.keep.trans (mupd_keep u₂)).mono (by simp), ?_, ?_⟩
    · rw [u₂.mem, e₁, o₁.mem, bytesAt_writeW32, bswap32_bytes v]
    · rw [u₂.mem, o₁.mem]; exact frame_writeW32 _ _ _
  split
  · rename_i h
    simp only [List.cons_append, List.nil_append]
    refine wp_li h fun s₁ u₁ => ?_
    refine fin s₁ (upd_only u₁) ?_
    rw [u₁.gpr]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega_using [h]
  · rw [WP.block_append_iff]
    refine WP.mono (ByteLoad.li32_ok (s := s) (d := .t0) _) fun s₁ e => ?_
    subst e
    exact fin _ (only_write _ _ _) (by rw [RegUpd.gpr_write_self, lo32_sext])

/-- The bytes of `writeBytes` where it wrote them. -/
private theorem bytesAt_writeBytes (m : Mem) (a : Addr) (xs : List Byte) (h : xs.length < 2 ^ 64) :
    bytesAt (WriteBytes.writeBytes m a xs) a xs.length = xs :=
  bytesAt_eq_of rfl fun i hi => by
    simp only [WriteBytes.writeBytes, Mem.sub_ofNat_toNat a (show i < 2 ^ 64 by omega_using [hi, h]), hi, ite_true]

private theorem beBytes4 (x : BitVec 64) :
    ByteLoad.beBytes 4 x = Spec.SlhDsa.toByte x.toNat 4 := by
  simp only [ByteLoad.beBytes, Spec.SlhDsa.toByte]
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.mp hj
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rcases (by omega_using [hj'] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceSub, Nat.reduceMul, Nat.reducePow, Nat.div_one] <;> omega_using []

/-- `setFieldR b d r`: the field at `b + d` (at any address) set to the low
32 bits of the register `r` (`toByte` writes the low four bytes of
`(s.gpr r).toNat`), big-endian, a byte at a time through `t0`. -/
theorem setFieldR_ok {b r : Reg} (hb : b ≠ .t0) (hr0 : r ≠ .t0) {d : Nat}
    (hd : d + 4 ≤ 2048) (hin : InRegions s.wr (s.gpr b + BitVec.ofNat 64 d) 4)
    (k : ∀ s', FieldPost s s' (s.gpr b + BitVec.ofNat 64 d) (s.gpr r).toNat → WP isa (.block is) s' Q) :
    WP isa (.block (setFieldR b d r ++ is)) s Q := by
  unfold setFieldR
  rw [WP.block_append_iff]
  refine WP.mono (ByteLoad.storeBE_ok (s := s) (Ne.symm hr0) (Ne.symm hb) (by decide) (by decide) hd
    fun j hj => by rw [← addr_add]; exact InRegions.sub hin (by omega_using [hj])) fun s' e => ?_
  subst e
  refine k _ ⟨⟨fun g hg => ?_, rfl, rfl, rfl⟩, ?_, ?_⟩
  · rw [RegUpd.gpr_write_of_ne _ _ (by simpa using hg)]
  · rw [RegUpd.mem_write]
    show bytesAt (WriteBytes.writeBytes s.mem _ (ByteLoad.beBytes 4 (s.gpr r))) _ 4 = _
    have := bytesAt_writeBytes s.mem (s.gpr b + BitVec.ofNat 64 d) (ByteLoad.beBytes 4 (s.gpr r)) (by
      rw [ByteLoad.beBytes_length]; decide)
    rw [ByteLoad.beBytes_length] at this
    rw [this, beBytes4]
  · rw [RegUpd.mem_write]
    exact WriteBytes.writeBytes_frame _ _ _ (by
      rw [ByteLoad.beBytes_length]; exact Region.contains_self _ _)

end

/-! ## Saving and restoring registers -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem zipIdx_map_eq {β : Type} (rs : List Reg) (f : Reg → Nat → β) :
    rs.zipIdx.map (fun p => f p.1 p.2) = (List.range rs.length).map fun i => f (rs.getD i .ra) i := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.length_map, List.length_zipIdx] at h₁
  simp [List.getElem_zipIdx, List.getD_eq_getElem?_getD, h₁]

/-- `saveRegsAt o b rs`: register `rs[i]` to the doubleword at `b + o + 8i`. -/
theorem saveRegsAt_ok {o : Nat} {b : Reg} {rs : List Reg} (ho : o + 8 * rs.length ≤ 2048)
    (hal : (s.gpr b + BitVec.ofNat 64 o).toNat % 8 = 0)
    (hout : InRegions s.wr (s.gpr b + BitVec.ofNat 64 o) (8 * rs.length))
    (k : ∀ s', Keep [] s s' → (∀ i (h : i < rs.length),
        s'.mem.readW (s.gpr b + BitVec.ofNat 64 (o + 8 * i)) 64 = s.gpr rs[i]) →
      Frame [⟨s.gpr b + BitVec.ofNat 64 o, 8 * rs.length⟩] s.mem s'.mem → WP isa (.block is) s' Q) :
    WP isa (.block (saveRegsAt o b rs ++ is)) s Q := by
  have e : saveRegsAt o b rs = (List.range rs.length).map fun i => .store .d (rs.getD i .ra) b (o + 8 * i) :=
    zipIdx_map_eq rs fun r i => Instr.store .d r b (o + 8 * i)
  rw [e]
  have h : ∀ q ≤ rs.length, ∀ {rest : List Instr},
      (∀ st, Keep [] s st → st.gpr = s.gpr → (∀ i < q, st.mem.readW (s.gpr b + BitVec.ofNat 64 (o + 8 * i)) 64 =
          s.gpr (rs.getD i .ra)) →
        Frame [⟨s.gpr b + BitVec.ofNat 64 o, 8 * rs.length⟩] s.mem st.mem → WP isa (.block rest) st Q) →
      WP isa (.block ((List.range q).map (fun i => .store .d (rs.getD i .ra) b (o + 8 * i)) ++ rest)) s Q := by
    intro q
    induction q with
    | zero => intro _ rest k'; exact k' s (Keep.refl _ _) rfl (fun i hi => absurd hi (by omega_using [])) (Frame.refl _ _)
    | succ q ih =>
      intro hq rest k'
      rw [List.range_succ, List.map_append, List.append_assoc]
      refine ih (by omega_using [hq]) fun st k₁ g₁ z₁ f₁ => ?_
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      refine wp_sdo (a := s.gpr b + BitVec.ofNat 64 (o + 8 * q)) (by omega_using [ho, hq])
        (by rw [g₁]) (by rw [← addr_add]; exact al8_add hal q)
        (by rw [k₁.wr, ← addr_add]; exact InRegions.sub hout (by omega_using [hq]))
        fun st' k₂ m₂ => k' st' (k₁.trans k₂) (by funext r; rw [k₂.gpr r (by simp), g₁]) (fun i hi => ?_) ?_
      · rw [m₂, g₁]
        by_cases e : i = q
        · subst e; exact Mem.readW_writeW_self64 _ _ _
        · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega_using [e, hi]) (by omega_using [ho, hq, hi])
            (by omega_using [ho, hq])) (by decide)]
          exact z₁ i (by omega_using [hi, e])
      · rw [m₂, ← addr_add]
        exact f₁.writeW (List.mem_singleton_self _) _
          (Offset.contains_base _ (by omega_using [hq]) (by omega_using [hq, ho]))
  exact h _ (Nat.le_refl _) fun st k₁ _ z₁ f₁ => k st k₁ (fun i hi => by
    rw [z₁ i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]) f₁

/-- Loads of the registers `L.map (·.1)`, none `s2`, from `s2 + o + 8i`. -/
private theorem loads_ok {o : Nat} :
    ∀ (L : List (Reg × Nat)) {st : State} {rest : List Instr}, (∀ p ∈ L, p.1 ≠ .s2) → (L.map (·.1)).Nodup →
      (∀ p ∈ L, o + 8 * p.2 < 2048 ∧ (st.gpr .s2 + BitVec.ofNat 64 (o + 8 * p.2)).toNat % 8 = 0 ∧
        InRegions (st.rd ++ st.wr) (st.gpr .s2 + BitVec.ofNat 64 (o + 8 * p.2)) 8) →
      (∀ st', Only (L.map (·.1)) st st' →
        (∀ p ∈ L, st'.gpr p.1 = st.mem.readW (st.gpr .s2 + BitVec.ofNat 64 (o + 8 * p.2)) 64) →
        WP isa (.block rest) st' Q) →
      WP isa (.block (L.map (fun p => .load .d p.1 .s2 (o + 8 * p.2)) ++ rest)) st Q
  | [], st, rest, _, _, _, k => k st (Only.refl _ _) fun p hp => absurd hp List.not_mem_nil
  | q :: L, st, rest, h19, hnd, hb, k => by
    simp only [List.map_cons, List.cons_append]
    have hq := hb q List.mem_cons_self
    have hq19 := h19 q List.mem_cons_self
    simp only [List.map_cons, List.nodup_cons] at hnd
    refine wp_ldo (a := st.gpr .s2 + BitVec.ofNat 64 (o + 8 * q.2)) hq.1 rfl hq.2.1 hq.2.2 fun s₁ o₁ e₁ => ?_
    have g₁ : s₁.gpr .s2 = st.gpr .s2 := o₁.get .s2 (by simpa using hq19.symm)
    refine loads_ok L (fun p hp => h19 p (List.mem_cons_of_mem _ hp)) hnd.2 (fun p hp => by
        rw [o₁.rd, o₁.wr, g₁]; exact hb p (List.mem_cons_of_mem _ hp)) fun st' o' v' => k st' ?_ ?_
    · exact (o₁.trans o').mono (by simp)
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · rw [o'.get _ hnd.1, e₁]
      · rw [v' p hp, o₁.mem, g₁]

theorem nodup_fst {l : List (Reg × Nat)} (h : (l.map (·.1)).Nodup) (P : Reg × Nat → Bool) :
    ((l.filter P).map (·.1)).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases hp : P a
    · simp only [List.filter_cons, hp, ite_true, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => h.1 ?_, ih h.2⟩
      obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
      exact List.mem_map.mpr ⟨b, (List.mem_filter.mp hb).1, e⟩
    · simp only [List.filter_cons, hp]; exact ih h.2

/-- `restoreRegsAt o rs`: register `rs[i]` from the doubleword at
`s2 + o + 8i`, for distinct `rs` (`s2` last). -/
theorem restoreRegsAt_ok {o : Nat} {rs : List Reg} (hnd : rs.Nodup) (ho : o + 8 * rs.length ≤ 2048)
    (hal : (s.gpr .s2 + BitVec.ofNat 64 o).toNat % 8 = 0)
    (hin : InRegions (s.rd ++ s.wr) (s.gpr .s2 + BitVec.ofNat 64 o) (8 * rs.length))
    (k : ∀ s', Only rs s s' → (∀ i (h : i < rs.length),
        s'.gpr rs[i] = s.mem.readW (s.gpr .s2 + BitVec.ofNat 64 (o + 8 * i)) 64) → WP isa (.block is) s' Q) :
    WP isa (.block (restoreRegsAt o rs ++ is)) s Q := by
  have hz : (rs.zipIdx.map (·.1)).Nodup := by rw [List.zipIdx_map_fst]; exact hnd
  have hmem : ∀ p ∈ rs.zipIdx, ∀ st : State, st.gpr .s2 = s.gpr .s2 → st.rd = s.rd → st.wr = s.wr →
      o + 8 * p.2 < 2048 ∧ (st.gpr .s2 + BitVec.ofNat 64 (o + 8 * p.2)).toNat % 8 = 0 ∧
        InRegions (st.rd ++ st.wr) (st.gpr .s2 + BitVec.ofNat 64 (o + 8 * p.2)) 8 := by
    intro p hp st g r w
    obtain ⟨-, h₂, -⟩ := List.mem_zipIdx (x := p.1) (i := p.2) hp
    refine ⟨by omega_using [ho, h₂], by rw [g, ← addr_add]; exact al8_add hal _, ?_⟩
    rw [g, r, w, ← addr_add]; exact InRegions.sub hin (by omega_using [h₂])
  simp only [restoreRegsAt, List.append_assoc]
  refine loads_ok _ (fun p hp => by simpa using (List.mem_filter.mp hp).2) (nodup_fst hz _)
    (fun p hp => hmem p (List.mem_filter.mp hp).1 s rfl rfl rfl) fun s₁ o₁ v₁ => ?_
  have g₁ : s₁.gpr .s2 = s.gpr .s2 := o₁.gpr .s2 fun h => by
    obtain ⟨p, hp, e⟩ := List.mem_map.mp h
    have := (List.mem_filter.mp hp).2
    simp [e] at this
  have hidx : ∀ i (h : i < rs.length), (rs[i], i) ∈ rs.zipIdx := fun i h => by
    have := List.getElem_mem (l := rs.zipIdx) (n := i) (by simpa using h)
    simpa [List.getElem_zipIdx] using this
  have hnd2 := nodup_fst hz (fun p => p.1 == .s2)
  generalize hL : rs.zipIdx.filter (fun p => p.1 == .s2) = L₂ at hnd2
  have hL₂ : ∀ p ∈ L₂, p.1 = .s2 ∧ p ∈ rs.zipIdx := fun p hp => by
    rw [← hL] at hp; have := List.mem_filter.mp hp; exact ⟨by simpa using this.2, this.1⟩
  have fin : ∀ s₂ : State, Only (L₂.map (·.1)) s₁ s₂ →
      (∀ i (h : i < rs.length), rs[i] = .s2 → s₂.gpr .s2 = s.mem.readW (s.gpr .s2 + BitVec.ofNat 64 (o + 8 * i)) 64) →
      WP isa (.block is) s₂ Q := fun s₂ o₂ v₂ => k s₂ ((o₁.trans o₂).mono fun r hr => by
        rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
          rw [List.mem_filter] at hp
          have := (List.mem_zipIdx (x := p.1) (i := p.2) hp.1)
          rw [this.2.2]; exact List.getElem_mem _
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
          have := List.mem_zipIdx (x := p.1) (i := p.2) (hL₂ p hp).2
          rw [this.2.2]; exact List.getElem_mem _) fun i h => by
        by_cases e : rs[i] = .s2
        · rw [e]; exact v₂ i h e
        · rw [o₂.get _ (fun hm => by
            obtain ⟨p, hp, ep⟩ := List.mem_map.mp hm
            exact e (ep ▸ (hL₂ p hp).1))]
          exact v₁ (rs[i], i) (List.mem_filter.mpr ⟨hidx i h, by simpa using e⟩)
  rcases L₂ with _ | ⟨p, _ | ⟨p', L⟩⟩
  · simp only [List.map_nil, List.nil_append]
    refine fin s₁ (Only.refl _ _) fun i h e => absurd (hL ▸ List.mem_filter.mpr
      ⟨hidx i h, by simp [e]⟩ : (rs[i], i) ∈ ([] : List (Reg × Nat))) List.not_mem_nil
  · obtain ⟨hp1, hpz⟩ := hL₂ p List.mem_cons_self
    obtain ⟨-, hp2, hpr⟩ := List.mem_zipIdx (x := p.1) (i := p.2) hpz
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rw [hp1]
    refine wp_ldo (a := s₁.gpr .s2 + BitVec.ofNat 64 (o + 8 * p.2)) (by omega_using [ho, hp2])
      rfl (by rw [g₁, ← addr_add]; exact al8_add hal _)
      (by rw [o₁.rd, o₁.wr, g₁, ← addr_add]; exact InRegions.sub hin (by omega_using [hp2])) fun s₂ o₂ e₂ =>
        fin s₂ (by rw [List.map_cons, List.map_nil, hp1]; exact o₂) fun i h e => ?_
    have hi : i = p.2 := by
      have hm : (rs[i], i) ∈ [p] := hL ▸ List.mem_filter.mpr ⟨hidx i h, by simp [e]⟩
      rw [← List.mem_singleton.mp hm]
    subst hi
    rw [e₂, o₁.mem, g₁]
  · obtain ⟨h₁, -⟩ := hL₂ p List.mem_cons_self
    obtain ⟨h₂, -⟩ := hL₂ p' (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, h₁, h₂, true_or, not_true_eq_false, false_and]
      at hnd2

end

/-! ## Words written one at a time -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- Byte `q` of a byte range, through the doubleword `j` it is in. -/
theorem byte_split (D : Addr) {j q : Nat} (h₁ : 8 * j ≤ q) :
    D + BitVec.ofNat 64 q = D + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 (q - 8 * j) := by
  rw [addr_add, Nat.add_sub_cancel' h₁]

/-- Blocks `f j` that each write the `j`-th doubleword of the `8w` bytes at
`D`, a word whose bytes are `B (8j + r)`, reading them from bytes of `D`
not yet written: the `8w` bytes become `B`'s. `B` is any function of the
first state's memory, and each block may change only the registers `Rs`. -/
theorem words_steps {Rs : List Reg} {f : Nat → List Instr} {D : Addr} {w : Nat} (B : Nat → Byte)
    (hw : 8 * w ≤ 2 ^ 64)
    (hstep : ∀ j < w, ∀ st, Keep Rs s st → Frame [⟨D, 8 * w⟩] s.mem st.mem →
      (∀ q, 8 * j ≤ q → q < 8 * w → st.mem (D + BitVec.ofNat 64 q) = s.mem (D + BitVec.ofNat 64 q)) →
      WP isa (.block (f j)) st fun st' => Keep Rs st st' ∧ ∃ V : BitVec 64,
        st'.mem = st.mem.writeW (D + BitVec.ofNat 64 (8 * j)) V ∧ ∀ r < 8, V.extractLsb' (8 * r) 8 = B (8 * j + r)) :
    WP isa (.block ((List.range w).flatMap f)) s fun s' =>
      Keep Rs s s' ∧ Frame [⟨D, 8 * w⟩] s.mem s'.mem ∧ ∀ q < 8 * w, s'.mem (D + BitVec.ofNat 64 q) = B q := by
  refine WP.mono (wp_range_flatMap (P := fun j st => j ≤ w → Keep Rs s st ∧ Frame [⟨D, 8 * w⟩] s.mem st.mem ∧
      (∀ q < 8 * j, st.mem (D + BitVec.ofNat 64 q) = B q) ∧
      (∀ q, 8 * j ≤ q → q < 8 * w → st.mem (D + BitVec.ofNat 64 q) = s.mem (D + BitVec.ofNat 64 q)))
    w (fun _ => ⟨Keep.refl _ _, Frame.refl _ _, fun q hq => absurd hq (by omega_using []), fun _ _ _ => rfl⟩)
    fun j hj st hP => ?_) fun s' h => ?_
  · obtain ⟨k₁, f₁, b₁, u₁⟩ := hP (by omega_using [hj])
    refine WP.mono (hstep j hj st k₁ f₁ u₁) fun st' ⟨k₂, V, m₂, v₂⟩ _ => ?_
    have hw8 : 8 * j + 8 ≤ 8 * w := by omega_using [hj]
    refine ⟨(k₁.trans k₂).mono (by simp), ?_, fun q hq => ?_, fun q h₁ h₂ => ?_⟩
    · rw [m₂]
      exact f₁.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ hw8 (by omega_using [hw8, hw]))
    · rw [m₂]
      by_cases c : q < 8 * j
      · rw [writeW64_out _ _ _ (.inl c) (by omega_using [hw8, hw]) (by omega_using [hq, hw8, hw])]
        exact b₁ q c
      · rw [byte_split D (j := j) (q := q) (by omega_using [c]), writeW64_in _ _ _ (by omega_using [c, hq]), v₂ _
          (by omega_using [c, hq]), Nat.add_sub_cancel' (by omega_using [c])]
    · rw [m₂, writeW64_out _ _ _ (.inr (by omega_using [h₁])) (by omega_using [hw8, hw]) (by omega_using [h₂, hw])]
      exact u₁ q (by omega_using [h₁]) h₂
  · obtain ⟨k₁, f₁, b₁, -⟩ := h (Nat.le_refl _)
    exact ⟨k₁, f₁, b₁⟩

/-- A byte the frame of a write in `D` keeps, at `S + q`, `S` apart from `D`. -/
theorem src_byte {m m' : Mem} {D S : Addr} {L q : Nat} (hf : Frame [⟨D, L⟩] m m')
    (hdis : Region.Disjoint ⟨D, L⟩ ⟨S, L⟩) (hL : L ≤ 2 ^ 64) (hq : q < L) :
    m' (S + BitVec.ofNat 64 q) = m (S + BitVec.ofNat 64 q) :=
  hf.bytes (R := ⟨S, L⟩) (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact hdis.symm) hL hq

/-- What a copy needs of its operands: `8w` bytes from `Src` to `Dst`, apart. -/
structure CopyOk (s : State) (Src Dst : Addr) (w : Nat) : Prop where
  hin : InRegions (s.rd ++ s.wr) Src (8 * w)
  hout : InRegions s.wr Dst (8 * w)
  hdis : Region.Disjoint ⟨Dst, 8 * w⟩ ⟨Src, 8 * w⟩
  hw : 8 * w ≤ 2 ^ 64

/-- `copyWords t d₂ sr d₁ w`: the `8w` bytes at `sr + d₁` copied to the `8w`
bytes at `t + d₂`, both 8-byte aligned and apart; only `t6` changes. -/
theorem copyWords_ok {t sr : Reg} (ht : t ≠ .t6) (hs : sr ≠ .t6) {d₁ d₂ w : Nat}
    (h₁ : d₁ + 8 * w ≤ 2048) (h₂ : d₂ + 8 * w ≤ 2048)
    (hal₁ : (s.gpr sr + BitVec.ofNat 64 d₁).toNat % 8 = 0) (hal₂ : (s.gpr t + BitVec.ofNat 64 d₂).toNat % 8 = 0)
    (c : CopyOk s (s.gpr sr + BitVec.ofNat 64 d₁) (s.gpr t + BitVec.ofNat 64 d₂) w)
    (k : ∀ s', Keep [.t6] s s' → Frame [⟨s.gpr t + BitVec.ofNat 64 d₂, 8 * w⟩] s.mem s'.mem →
      bytesAt s'.mem (s.gpr t + BitVec.ofNat 64 d₂) (8 * w) = bytesAt s.mem (s.gpr sr + BitVec.ofNat 64 d₁) (8 * w) →
      WP isa (.block is) s' Q) :
    WP isa (.block (copyWords t d₂ sr d₁ w ++ is)) s Q := by
  rw [WP.block_append_iff]
  refine WP.mono (words_steps (Rs := [.t6]) (f := fun i =>
      [.load .d .t6 sr (d₁ + 8 * i), .store .d .t6 t (d₂ + 8 * i)])
    (fun q => s.mem (s.gpr sr + BitVec.ofNat 64 d₁ + BitVec.ofNat 64 q)) c.hw fun j hj st k₁ f₁ _ => ?_)
    fun s' ⟨k₁, f₁, b₁⟩ => k s' k₁ f₁ (bytesAt_ext b₁)
  have gs : st.gpr sr = s.gpr sr := k₁.get sr (by simpa using hs)
  have gt : st.gpr t = s.gpr t := k₁.get t (by simpa using ht)
  refine wp_ldo (a := s.gpr sr + BitVec.ofNat 64 d₁ + BitVec.ofNat 64 (8 * j)) (by omega_using [h₁, hj])
    (by rw [gs, addr_add]) (al8_add hal₁ j)
    (by rw [k₁.rd, k₁.wr]; exact InRegions.sub c.hin (by omega_using [hj])) fun s₁ o₁ e₁ => ?_
  refine wp_sdo (a := s.gpr t + BitVec.ofNat 64 d₂ + BitVec.ofNat 64 (8 * j)) (by omega_using [h₂, hj])
    (by rw [o₁.get t (by simpa using ht), gt, addr_add]) (al8_add hal₂ j)
    (by rw [o₁.wr, k₁.wr]; exact InRegions.sub c.hout (by omega_using [hj])) fun s₂ k₂ m₂ =>
      WP.block_nil ⟨(o₁.keep.trans k₂).mono (by simp), _, by rw [m₂, o₁.mem, e₁], fun r hr => ?_⟩
  rw [byte_readW64 _ _ hr, addr_add, src_byte f₁ c.hdis c.hw (by omega_using [hr, hj])]

end

/-! ## Copies and zeroing at any address -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- The temporaries of the byte-at-a-time accesses. -/
abbrev tmpU : List Reg := [.a5, .a6, .a7]

/-- `copyWordsU t d₂ sr d₁ w`: the `8w` bytes at `sr + d₁`, at any address,
copied to the `8w` bytes at `t + d₂`, 8-byte aligned and apart; only
`a5`–`a7` change. -/
theorem copyWordsU_ok {t sr : Reg} (ht : t ∉ tmpU) (hs : sr ∉ tmpU) {d₁ d₂ w : Nat}
    (h₁ : d₁ + 8 * w ≤ 2048) (h₂ : d₂ + 8 * w ≤ 2048) (hal₂ : (s.gpr t + BitVec.ofNat 64 d₂).toNat % 8 = 0)
    (c : CopyOk s (s.gpr sr + BitVec.ofNat 64 d₁) (s.gpr t + BitVec.ofNat 64 d₂) w)
    (k : ∀ s', Keep tmpU s s' → Frame [⟨s.gpr t + BitVec.ofNat 64 d₂, 8 * w⟩] s.mem s'.mem →
      bytesAt s'.mem (s.gpr t + BitVec.ofNat 64 d₂) (8 * w) = bytesAt s.mem (s.gpr sr + BitVec.ofNat 64 d₁) (8 * w) →
      WP isa (.block is) s' Q) :
    WP isa (.block (copyWordsU t d₂ sr d₁ w ++ is)) s Q := by
  rw [WP.block_append_iff]
  refine WP.mono (words_steps (Rs := tmpU) (f := fun i =>
      Impl.Words64.RISCV64.loadLE64 .a5 .a6 .a7 sr (d₁ + 8 * i) ++ ([.store .d .a5 t (d₂ + 8 * i)] : List Instr))
    (fun q => s.mem (s.gpr sr + BitVec.ofNat 64 d₁ + BitVec.ofNat 64 q)) c.hw fun j hj st k₁ f₁ _ => ?_)
    fun s' ⟨k₁, f₁, b₁⟩ => k s' k₁ f₁ (bytesAt_ext b₁)
  have gs : st.gpr sr = s.gpr sr := k₁.get sr hs
  have gt : st.gpr t = s.gpr t := k₁.get t ht
  have hs' : ∀ r ∈ tmpU, sr ≠ r := fun r hr e => hs (e ▸ hr)
  rw [WP.block_append_iff]
  refine WP.mono (Words64.loadLE64_ok (s := st) (d := .a5) (tmp := .a6) (tmp2 := .a7) (n := sr) (off := d₁ + 8 * j)
    (hs' _ (by simp)).symm (hs' _ (by simp)).symm (by decide) (hs' _ (by simp)).symm (by decide) (by decide)
    (by omega_using [h₁, hj]) (by rw [gs, ← addr_add, k₁.rd, k₁.wr]; exact InRegions.sub c.hin (by omega_using [hj])))
    fun s₁ u₁ => ?_
  refine wp_sdo (a := s.gpr t + BitVec.ofNat 64 d₂ + BitVec.ofNat 64 (8 * j)) (by omega_using [h₂, hj])
    (by rw [u₁.other t (fun e => ht (e ▸ by simp)) (fun e => ht (e ▸ by simp)) (fun e => ht (e ▸ by simp)), gt,
      addr_add]) (al8_add hal₂ j)
    (by rw [u₁.wr, k₁.wr]; exact InRegions.sub c.hout (by omega_using [hj])) fun s₂ k₂ m₂ =>
      WP.block_nil ⟨((⟨fun r hr => u₁.other r (fun e => hr (e ▸ by simp)) (fun e => hr (e ▸ by simp))
        (fun e => hr (e ▸ by simp)), u₁.rd, u₁.wr, u₁.sp⟩ : Keep tmpU st s₁).trans k₂).mono (by simp), _,
        by rw [m₂, u₁.mem, u₁.gpr], fun r hr => ?_⟩
  rw [gs, byte_readW64 _ _ hr, addr_add (s.gpr sr) (d₁ + 8 * j) r, Nat.add_assoc, ← addr_add (s.gpr sr) d₁ (8 * j + r),
    src_byte f₁ c.hdis c.hw (by omega_using [hr, hj])]

/-- `copyWordsUD t d₂ sr d₁ w`: the `8w` bytes at `sr + d₁`, 8-byte aligned,
copied to the `8w` bytes at `t + d₂`, at any address and apart; only
`a5`–`a7` change. -/
theorem copyWordsUD_ok {t sr : Reg} (ht : t ∉ tmpU) (hs : sr ∉ tmpU) {d₁ d₂ w : Nat}
    (h₁ : d₁ + 8 * w ≤ 2048) (h₂ : d₂ + 8 * w ≤ 2048) (hal₁ : (s.gpr sr + BitVec.ofNat 64 d₁).toNat % 8 = 0)
    (c : CopyOk s (s.gpr sr + BitVec.ofNat 64 d₁) (s.gpr t + BitVec.ofNat 64 d₂) w)
    (k : ∀ s', Keep tmpU s s' → Frame [⟨s.gpr t + BitVec.ofNat 64 d₂, 8 * w⟩] s.mem s'.mem →
      bytesAt s'.mem (s.gpr t + BitVec.ofNat 64 d₂) (8 * w) = bytesAt s.mem (s.gpr sr + BitVec.ofNat 64 d₁) (8 * w) →
      WP isa (.block is) s' Q) :
    WP isa (.block (copyWordsUD t d₂ sr d₁ w ++ is)) s Q := by
  rw [WP.block_append_iff]
  refine WP.mono (words_steps (Rs := tmpU) (f := fun i =>
      (.load .d .a5 sr (d₁ + 8 * i) : Instr) :: Impl.Words64.RISCV64.storeLE64 .a5 .a6 .a7 t (d₂ + 8 * i))
    (fun q => s.mem (s.gpr sr + BitVec.ofNat 64 d₁ + BitVec.ofNat 64 q)) c.hw fun j hj st k₁ f₁ _ => ?_)
    fun s' ⟨k₁, f₁, b₁⟩ => k s' k₁ f₁ (bytesAt_ext b₁)
  have gs : st.gpr sr = s.gpr sr := k₁.get sr hs
  have gt : st.gpr t = s.gpr t := k₁.get t ht
  have ht' : ∀ r ∈ tmpU, t ≠ r := fun r hr e => ht (e ▸ hr)
  refine wp_ldo (a := s.gpr sr + BitVec.ofNat 64 d₁ + BitVec.ofNat 64 (8 * j)) (by omega_using [h₁, hj])
    (by rw [gs, addr_add]) (al8_add hal₁ j)
    (by rw [k₁.rd, k₁.wr]; exact InRegions.sub c.hin (by omega_using [hj])) fun s₁ o₁ e₁ => ?_
  have g₁ : s₁.gpr t = s.gpr t := by rw [o₁.get t (by simpa using ht' .a5 (by simp)), gt]
  refine WP.mono (Words64.storeLE64_ok (s := s₁) (v := .a5) (tmp := .a6) (tmp2 := .a7) (n := t) (off := d₂ + 8 * j)
    (by decide) (ht' _ (by simp)).symm (by decide) (ht' _ (by simp)).symm (by omega_using [h₂, hj])
    (by rw [g₁, ← addr_add, o₁.wr, k₁.wr]; exact InRegions.sub c.hout (by omega_using [hj]))) fun s₂ ⟨g₂, m₂, r₂, w₂, p₂⟩ =>
      ⟨(o₁.keep.trans (⟨fun r hr => g₂ r (fun e => hr (e ▸ by simp)) (fun e => hr (e ▸ by simp)), r₂, w₂, p₂⟩ :
        Keep tmpU s₁ s₂)).mono (by simp), s₁.gpr .a5, by rw [m₂, g₁, o₁.mem, ← addr_add], fun r hr => ?_⟩
  rw [e₁, byte_readW64 _ _ hr, addr_add (s.gpr sr + BitVec.ofNat 64 d₁) (8 * j) r,
    src_byte f₁ c.hdis c.hw (by omega_using [hr, hj])]

/-- `bne`'s condition. -/
theorem evalNeK (s : State) (x y : Reg) : isa.eval (.ne x y) s = some (s.gpr x != s.gpr y) := rfl

/-- The loop of `copyLoop`, with `m` of the `n` bytes left. -/
structure CopyL (s : State) (src dst tmp : Reg) (A D : Addr) (n m : Nat) (st : State) : Prop where
  pos : 0 < m
  le : m ≤ n
  keep : Keep [tmp, src, dst] s st
  src : st.gpr src = A + BitVec.ofNat 64 (n - m)
  dst : st.gpr dst = D + BitVec.ofNat 64 (n - m)
  frame : Frame [⟨D, n⟩] s.mem st.mem
  done : ∀ q < n - m, st.mem (D + BitVec.ofNat 64 q) = s.mem (A + BitVec.ofNat 64 q)

/-- `copyLoop src dst e tmp`: the `n` bytes at `A` (in `src`) copied to the
`n` bytes at `D` (in `dst`, with `e = D + n`), each at any address and apart,
`0 < n < 2048`; only `tmp`, `src` and `dst` change, the pointers to past the
bytes. -/
theorem copyLoop_ok {src dst e tmp : Reg} (h₁ : tmp ≠ src) (h₂ : tmp ≠ dst) (h₃ : src ≠ dst)
    (h₄ : e ∉ [tmp, src, dst]) {A D : Addr} {n : Nat} (hn0 : 0 < n) (hn : n < 2048)
    (hA : s.gpr src = A) (hD : s.gpr dst = D) (hE : s.gpr e = D + BitVec.ofNat 64 n)
    (hin : InRegions (s.rd ++ s.wr) A n) (hout : InRegions s.wr D n) (hdis : Region.Disjoint ⟨D, n⟩ ⟨A, n⟩)
    {Q' : State → Prop}
    (k : ∀ s', Keep [tmp, src, dst] s s' → s'.gpr src = A + BitVec.ofNat 64 n →
      s'.gpr dst = D + BitVec.ofNat 64 n → Frame [⟨D, n⟩] s.mem s'.mem →
      bytesAt s'.mem D n = bytesAt s.mem A n → Q' s') :
    WP isa (copyLoop src dst e tmp) s Q' := by
  refine wpLoop (I := fun m st => CopyL s src dst tmp A D n m st) (fun m => !decide (m = 1)) (fun m => m - 1)
    (fun m st hI => ?_) n ⟨hn0, Nat.le_refl _, Keep.refl _ _, by rw [Nat.sub_self, BitVec.add_zero, hA],
      by rw [Nat.sub_self, BitVec.add_zero, hD], Frame.refl _ _, fun q hq => absurd hq (by omega_using [])⟩
  have hj : n - m < n := by omega_using [hI.pos, hI.le]
  refine wp_lbu (a := A + BitVec.ofNat 64 (n - m)) (by decide) (by rw [hI.src, BitVec.add_zero])
    (by rw [hI.keep.rd, hI.keep.wr]; exact InRegions.sub hin (by omega_using [hj])) fun s₁ u₁ => ?_
  refine wp_sb (a := D + BitVec.ofNat 64 (n - m)) (by decide)
    (by rw [u₁.other dst h₂.symm, hI.dst, BitVec.add_zero])
    (by rw [u₁.wr, hI.keep.wr]; exact InRegions.sub hout (by omega_using [hj])) fun s₂ u₂ => ?_
  refine wp_addi (imm := 1) (by decide) fun s₃ u₃ => wp_addi (imm := 1) (by decide) fun s₄ u₄ =>
    WP.block_nil ?_
  have hsrc : st.mem (A + BitVec.ofNat 64 (n - m)) = s.mem (A + BitVec.ofNat 64 (n - m)) :=
    byte_frame hI.frame fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (hdis.symm.sub_left (Offset.sub_base A (by omega_using [hj])))
  have hv : (s₁.gpr tmp).setWidth 8 = s.mem (A + BitVec.ofNat 64 (n - m)) := by
    rw [u₁.gpr, hsrc]; simp
  have m₄ : s₄.mem = st.mem.writeW (D + BitVec.ofNat 64 (n - m)) (s.mem (A + BitVec.ofNat 64 (n - m))) := by
    rw [u₄.mem, u₃.mem, u₂.mem, hv, u₁.mem]
  have K : Keep [tmp, src, dst] s s₄ :=
    ((((hI.keep.trans (upd_only u₁).keep).trans (mupd_keep u₂)).trans (upd_only u₃).keep).trans
      (upd_only u₄).keep).mono (by simp)
  have g₄s : s₄.gpr src = A + BitVec.ofNat 64 (n - m + 1) := by
    rw [u₄.other src h₃, u₃.gpr, u₂.gpr, u₁.other src h₁.symm, hI.src, addr_add]
  have g₄d : s₄.gpr dst = D + BitVec.ofNat 64 (n - m + 1) := by
    rw [u₄.gpr, u₃.other dst h₃.symm, u₂.gpr, u₁.other dst h₂.symm, hI.dst, addr_add]
  have g₄e : s₄.gpr e = D + BitVec.ofNat 64 n := by
    rw [K.get e h₄, hE]
  have hF : Frame [⟨D, n⟩] s.mem s₄.mem := by
    rw [m₄]
    exact hI.frame.writeW (List.mem_singleton_self _) _ (Offset.contains_base (n := 1) _ (by omega_using [hj])
      (by omega_using [hj, hn]))
  have hdone : ∀ q < n - m + 1, s₄.mem (D + BitVec.ofNat 64 q) = s.mem (A + BitVec.ofNat 64 q) := fun q hq => by
    rw [m₄]
    by_cases e : q = n - m
    · subst e; simp only [WriteBytes.writeW8_apply, ite_true]
    · rw [WriteBytes.writeW8_apply]
      simp only [Offset.add_ofNat_ne D (by omega_using [hq, hj, hn]) (by omega_using [hj, hn]) e, ite_false]
      exact hI.done q (by omega_using [hq, e])
  have hc : (s₄.gpr dst != s₄.gpr e) = !decide (m = 1) := by
    rw [g₄d, g₄e]
    by_cases e1 : m = 1
    · subst e1; rw [Nat.sub_add_cancel (by omega_using [hn0])]; simp
    · have := Offset.add_ofNat_ne D (a := n - m + 1) (b := n) (by omega_using [hn]) (by omega_using [hn])
        (by omega_using [hI.pos, hI.le, e1])
      simp [this, e1]
  refine ⟨by rw [evalNeK]; exact congrArg some hc, fun hc' => ?_, fun hc' => ⟨by omega_using [hI.pos], ?_⟩⟩
  · have hm : m = 1 := by simpa using hc'
    subst hm
    rw [Nat.sub_add_cancel (by omega_using [hn0])] at g₄s g₄d hdone
    exact k s₄ K g₄s g₄d hF (bytesAt_ext fun q hq => hdone q hq)
  · have hm : m ≠ 1 := by simpa using hc'
    have e' : n - (m - 1) = n - m + 1 := by omega_using [hI.pos, hI.le, hm]
    exact ⟨by omega_using [hI.pos, hm], by omega_using [hI.le], K, by rw [e', g₄s], by rw [e', g₄d], hF,
      by rw [e']; exact hdone⟩

/-- `zeroWords t d w`: the `8w` bytes at `t + d`, 8-byte aligned, zeroed;
only `t6` changes. -/
theorem zeroWords_ok {t : Reg} (ht : t ≠ .t6) {d w : Nat} (hd : d + 8 * w ≤ 2048)
    (hal : (s.gpr t + BitVec.ofNat 64 d).toNat % 8 = 0) (hw : 8 * w ≤ 2 ^ 64)
    (hout : InRegions s.wr (s.gpr t + BitVec.ofNat 64 d) (8 * w))
    (k : ∀ s', Keep [.t6] s s' → Frame [⟨s.gpr t + BitVec.ofNat 64 d, 8 * w⟩] s.mem s'.mem →
      bytesAt s'.mem (s.gpr t + BitVec.ofNat 64 d) (8 * w) = List.replicate (8 * w) 0 → WP isa (.block is) s' Q) :
    WP isa (.block (zeroWords t d w ++ is)) s Q := by
  simp only [zeroWords, List.cons_append]
  refine wp_li (imm := 0) (by decide) fun s₀ u₀ => ?_
  have g₀ : s₀.gpr t = s.gpr t := u₀.other t ht
  rw [List.map_eq_flatMap, WP.block_append_iff]
  refine WP.mono (words_steps (s := s₀) (Rs := []) (D := s.gpr t + BitVec.ofNat 64 d)
    (f := fun i => [.store .d .t6 t (d + 8 * i)])
    (fun _ => 0) hw fun j hj st k₁ _ _ => ?_) fun s' ⟨k₁, f₁, b₁⟩ => ?_
  · refine wp_sdo (a := s.gpr t + BitVec.ofNat 64 d + BitVec.ofNat 64 (8 * j)) (by omega_using [hd, hj])
      (by rw [k₁.get t (by simp), g₀, addr_add]) (al8_add hal j)
      (by rw [k₁.wr, u₀.wr]; exact InRegions.sub hout (by omega_using [hj])) fun s₂ k₂ m₂ =>
        WP.block_nil ⟨k₂, _, m₂, fun r _ => ?_⟩
    rw [k₁.get .t6 (by simp), u₀.gpr]
    apply BitVec.eq_of_toNat_eq; simp
  · rw [u₀.mem] at f₁
    refine k s' ⟨fun r hr => by rw [k₁.get r (by simp), u₀.other r (by simpa using hr)], by rw [k₁.rd, u₀.rd],
      by rw [k₁.wr, u₀.wr], by rw [k₁.sp, u₀.sp]⟩ f₁ ?_
    exact bytesAt_eq_of (by simp) fun q hq => by
      rw [b₁ q hq, List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hq]

end

/-- `bne`'s condition. -/
theorem evalNe (s : State) (x y : Reg) : isa.eval (.ne x y) s = some (s.gpr x != s.gpr y) := rfl

/-- `T + x` is `T` exactly when `x` is 0, for `x < 2⁶⁴`. -/
theorem add_ofNat_bne (T : Addr) {x : Nat} (hx : x < 2 ^ 64) :
    (T + BitVec.ofNat 64 x != T) = decide (x ≠ 0) := by
  by_cases h : x = 0
  · subst h; simp
  · have e : T + BitVec.ofNat 64 x ≠ T + BitVec.ofNat 64 0 := Offset.add_ofNat_ne T hx (by decide) h
    rw [BitVec.add_zero] at e
    simp [h, e]

/-- The loop of `zeroBytesL`, with `m` bytes left. -/
structure ZeroL (s : State) (t z a : Reg) (T : Addr) (b m : Nat) (st : State) : Prop where
  pos : 0 < m
  le : m ≤ b
  keep : Keep [z, a] s st
  z0 : st.gpr z = 0
  a : st.gpr a = T + BitVec.ofNat 64 m
  frame : Frame [⟨T, b⟩] s.mem st.mem
  done : ∀ q, m ≤ q → q < b → st.mem (T + BitVec.ofNat 64 q) = 0

/-- `zeroBytesL t z a b`: the `b` bytes at `t`, at any address, zeroed; only
`z` and `a` change. -/
theorem zeroBytesL_ok {s : State} {t z a : Reg} (hzt : z ≠ t) (hat : a ≠ t) (hza : z ≠ a) {b : Nat}
    (hb0 : 0 < b) (hb : b < 2048) {T : Addr} (hT : s.gpr t = T) (hout : InRegions s.wr T b)
    {Q : State → Prop} (k : ∀ s', Keep [z, a] s s' → Frame [⟨T, b⟩] s.mem s'.mem →
      bytesAt s'.mem T b = List.replicate b 0 → Q s') :
    WP isa (zeroBytesL t z a b) s Q := by
  unfold zeroBytesL
  refine WP.seq (wp_li (imm := 0) (by decide) fun s₀ u₀ => wp_addi hb fun s₁ u₁ => WP.block_nil ?_)
  have h₁ : ZeroL s t z a T b b s₁ :=
    ⟨hb0, Nat.le_refl _, ((upd_only u₀).keep.trans (upd_only u₁).keep).mono (by simp),
      by rw [u₁.other z hza, u₀.gpr]; rfl, by rw [u₁.gpr, u₀.other t hzt.symm, hT],
      by rw [u₁.mem, u₀.mem]; exact Frame.refl _ _, fun q h₁ h₂ => absurd h₂ (by omega_using [h₁])⟩
  refine wpLoop (I := fun m st => ZeroL s t z a T b m st) (fun m => !decide (m = 1)) (fun m => m - 1)
    (fun m st hI => ?_) b h₁
  have gt : st.gpr t = T := by rw [hI.keep.get t (by simp [hzt.symm, hat.symm]), hT]
  refine wp_subi (imm := 1) (by decide) fun s₂ u₂ => ?_
  have e₂ : s₂.gpr a = T + BitVec.ofNat 64 (m - 1) := by
    rw [u₂.gpr, hI.a, show T + BitVec.ofNat 64 m = T + BitVec.ofNat 64 (m - 1) + BitVec.ofNat 64 1 by
      rw [addr_add, Nat.sub_add_cancel hI.pos], BitVec.add_sub_cancel]
  refine wp_sb (a := T + BitVec.ofNat 64 (m - 1)) (by decide) (by rw [e₂, BitVec.add_zero])
    (by rw [u₂.wr, hI.keep.wr]; exact InRegions.sub hout (by omega_using [hI.pos, hI.le])) fun s₃ u₃ => WP.block_nil ?_
  have g₃ : ∀ r, s₃.gpr r = s₂.gpr r := fun r => by rw [u₃.gpr]
  have m₃ : s₃.mem = st.mem.writeW (T + BitVec.ofNat 64 (m - 1)) ((s₂.gpr z).setWidth 8) := by
    rw [u₃.mem, u₂.mem]
  have z₂ : s₂.gpr z = 0 := by rw [u₂.other z hza, hI.z0]
  have hdone : ∀ q, m - 1 ≤ q → q < b → s₃.mem (T + BitVec.ofNat 64 q) = 0 := fun q h₁ h₂ => by
    rw [m₃, WriteBytes.writeW8_apply, z₂]
    by_cases e : q = m - 1
    · subst e; simp only [ite_true]; decide
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (Offset.add_ofNat_ne T (by omega_using [h₂, hb])
        (by omega_using [hI.le, hb]) e))]
      exact hI.done q (by omega_using [h₁, e]) h₂
  have hF : Frame [⟨T, b⟩] s.mem s₃.mem := by
    rw [m₃]
    exact hI.frame.writeW (List.mem_singleton_self _) _ (Offset.contains_base (n := 1) _ (by omega_using [hI.pos, hI.le])
      (by omega_using [hI.le, hb]))
  have K : Keep [z, a] s s₃ := ((hI.keep.trans (upd_only u₂).keep).trans (mupd_keep u₃)).mono (by simp)
  have hc : decide (m - 1 ≠ 0) = !decide (m = 1) := by
    by_cases e : m = 1
    · subst e; rfl
    · simp only [e, decide_false, Bool.not_false, decide_eq_true_eq]; omega_using [hI.pos, e]
  refine ⟨by rw [evalNe, g₃, g₃, e₂, u₂.other t hat.symm, gt, add_ofNat_bne T (by omega_using [hI.le, hb]), hc],
    fun hc => ?_, fun hc => ⟨by omega_using [hI.pos], ?_⟩⟩
  · have hm : m = 1 := by simpa using hc
    refine k s₃ K hF (bytesAt_eq_of (by simp) fun q hq => ?_)
    rw [hdone q (by omega_using [hm]) hq, List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hq]
  · have hm : m ≠ 1 := by simpa using hc
    exact ⟨by omega_using [hI.pos, hm], by omega_using [hI.le], K, by rw [g₃, z₂],
      by rw [g₃, e₂], hF, hdone⟩
/-! ## Strings copied in and out of `scratch` in loops -/

/-- `copyN src dst o n`: the `n` bytes at `A` (in `src`) copied to the `n`
bytes at `D = dst + o`, each at any address and apart, through `a5`–`a7`;
only those and `src` change. -/
theorem copyN_ok {s : State} {src dst : Reg} (hs : src ∉ [Reg.a5, .a6, .a7]) {o n : Nat} (ho : o < 2048)
    (hn0 : 0 < n) (hn : n < 2048) {A D : Addr} (hA : s.gpr src = A) (hD : s.gpr dst + BitVec.ofNat 64 o = D)
    (hin : InRegions (s.rd ++ s.wr) A n) (hout : InRegions s.wr D n) (hdis : Region.Disjoint ⟨D, n⟩ ⟨A, n⟩)
    {Q' : State → Prop}
    (k : ∀ s', Keep [.a5, src, .a6, .a7] s s' → Frame [⟨D, n⟩] s.mem s'.mem →
      bytesAt s'.mem D n = bytesAt s.mem A n → Q' s') :
    WP isa (copyN src dst o n) s Q' := by
  have h5 : src ≠ .a5 := fun e => hs (by simp [e])
  have h6 : src ≠ .a6 := fun e => hs (by simp [e])
  have h7 : src ≠ .a7 := fun e => hs (by simp [e])
  unfold copyN
  refine WP.seq (wp_addi ho fun s₁ u₁ => wp_addi hn fun s₂ u₂ => WP.block_nil ?_)
  refine copyLoop_ok h5.symm (by decide) h6 (by simp [h7.symm]) hn0 hn
    (by rw [u₂.other _ h7, u₁.other _ h6, hA]) (by rw [u₂.other _ (by decide), u₁.gpr, hD])
    (by rw [u₂.gpr, u₁.gpr, hD]) (by rw [u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact hin)
    (by rw [u₂.wr, u₁.wr]; exact hout) hdis fun s' k' _ _ f' v' => k s'
      (((upd_only u₁).keep.trans ((upd_only u₂).keep.trans k')).mono (by simp))
      (by rw [u₂.mem, u₁.mem] at f'; exact f') (by rw [v', u₂.mem, u₁.mem])

/-- After `copyIn` of `K` strings of `n` bytes from `X` to `scratch + o + 32c`. -/
structure InPost (s : State) (S X : Addr) (o n K : Nat) (t : State) : Prop where
  keep : Keep [.a5, .a0, .a6, .a7] s t
  a0 : t.gpr .a0 = X + BitVec.ofNat 64 (n * K)
  frame : Frame [⟨at' S o, 32 * K⟩] s.mem t.mem
  keys : ∀ c < K, bytesAt t.mem (at' S (o + 32 * c)) n = bytesAt s.mem (X + BitVec.ofNat 64 (n * c)) n

/-- `copyIn a0 a6 a7 a5 s2 o n K`: the `K` strings of `n` bytes at `X` (in
`a0`, readable, at any address, apart from `scratch`) copied to
`scratch + o + 32c`, through `a5`–`a7`. -/
theorem copyIn_post {o n : Nat} (hn0 : 0 < n) (hn : n ≤ 32) {s : State} {S X : Addr} (hS : s.gpr .s2 = S)
    (hX : s.gpr .a0 = X) (hw : (⟨S, 65536⟩ : Region) ∈ s.wr) (hfit : S.toNat + 65536 ≤ 2 ^ 64) :
    ∀ K, o + 32 * K ≤ 2048 → InRegions (s.rd ++ s.wr) X (K * n) → Region.Disjoint ⟨S, 65536⟩ ⟨X, K * n⟩ →
      WP isa (copyIn .a0 .a6 .a7 .a5 .s2 o n K) s (InPost s S X o n K)
  | 0, _, _, _ => WP.block_nil ⟨Keep.refl _ _, by rw [Nat.mul_zero, BitVec.add_zero, hX], fun _ _ => rfl,
      fun c hc => absurd hc (by omega_using [])⟩
  | K + 1, ho, hin, hdis => by
    have hK : o + 32 * K ≤ 2048 := by omega_using [ho]
    have hKn : K * n + n = (K + 1) * n := (Nat.succ_mul _ _).symm
    have hinK : InRegions (s.rd ++ s.wr) X (K * n) := by
      have := InRegions.sub hin (k := 0) (m := K * n) (by omega_using [hKn]); rwa [BitVec.add_zero] at this
    have hdisK : Region.Disjoint ⟨S, 65536⟩ ⟨X, K * n⟩ := hdis.sub_right (by
      have := Offset.sub_base X (d := 0) (n := K * n) (k := (K + 1) * n) (by omega_using [hKn])
      rwa [BitVec.add_zero] at this)
    refine WP.seq (WP.mono (copyIn_post hn0 hn hS hX hw hfit K hK hinK hdisK) fun t ht => ?_)
    have gS : t.gpr .s2 = S := by rw [ht.keep.get .s2 (by decide), hS]
    refine WP.seq (wp_addi (imm := o + 32 * K) (by omega_using [ho]) fun t₁ u₁ =>
      wp_addi (imm := n) (by omega_using [hn]) fun t₂ u₂ => WP.block_nil ?_)
    have hD : t₂.gpr .a6 = at' S (o + 32 * K) := by rw [u₂.other .a6 (by decide), u₁.gpr, gS]
    have hE : t₂.gpr .a7 = at' S (o + 32 * K) + BitVec.ofNat 64 n := by
      rw [u₂.gpr, u₁.gpr, gS]
    have hA : t₂.gpr .a0 = X + BitVec.ofNat 64 (n * K) := by
      rw [u₂.other .a0 (by decide), u₁.other .a0 (by decide), ht.a0]
    have hnK : n * K + n ≤ (K + 1) * n := by rw [Nat.mul_comm n K]; omega_using [hKn]
    have hwt : (⟨S, 65536⟩ : Region) ∈ t₂.wr := by rw [u₂.wr, u₁.wr, ht.keep.wr]; exact hw
    have hsrc : ∀ {m : Mem}, Frame [⟨at' S o, 32 * K⟩] s.mem m →
        bytesAt m (X + BitVec.ofNat 64 (n * K)) n = bytesAt s.mem (X + BitVec.ofNat 64 (n * K)) n :=
      fun hf => bytesAt_frame hf (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (hdis.symm.sub_left (Offset.sub_base X hnK)).sub_right (Offset.sub_base S (by omega_using [hK])))
        (by omega_using [hn])
    refine copyLoop_ok (by decide) (by decide) (by decide) (by decide) hn0 (by omega_using [hn]) hA hD hE
      (by rw [u₂.rd, u₂.wr, u₁.rd, u₁.wr, ht.keep.rd, ht.keep.wr]; exact InRegions.sub hin hnK)
      (in_scr hwt (by omega_using [hK, hn]))
      ((hdis.symm.sub_left (Offset.sub_base X hnK)).sub_right (Offset.sub_base S (by omega_using [hK, hn]))).symm
      fun t' k' g₀ _ f' v' => ⟨((ht.keep.trans ((upd_only u₁).keep.trans (upd_only u₂).keep)).trans k').mono
        (by simp), by rw [g₀, addr_add, Nat.mul_succ], ?_, fun c hc => ?_⟩
    · rw [u₂.mem, u₁.mem] at f'
      refine (ht.frame.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩).trans
        (f'.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩)
      · simp only [List.mem_singleton] at hr; subst hr
        exact Offset.sub S (by omega_using []) (by omega_using [])
      · simp only [List.mem_singleton] at hr; subst hr
        exact Offset.sub S (by omega_using []) (by omega_using [hn])
    · rw [u₂.mem, u₁.mem] at f' v'
      by_cases e : c = K
      · subst e; rw [v', hsrc ht.frame]
      · rw [bytesAt_frame f' (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact Offset.disjoint S (by omega_using [hc, e, hn]) (by omega_using [hc, hK, hn, hfit])
            (by omega_using [hK, hn, hfit])) (by omega_using [hn])]
        exact ht.keys c (by omega_using [hc, e])

/-- After `copyOut` of `K` strings of `n` bytes from `scratch + o + 32c` to `D`. -/
structure OutPost (s : State) (S D : Addr) (o n K : Nat) (t : State) : Prop where
  keep : Keep [.a5, .a0, .a6, .a7] s t
  a0 : t.gpr .a0 = D + BitVec.ofNat 64 (n * K)
  frame : Frame [⟨D, K * n⟩] s.mem t.mem
  out : ∀ c < K, bytesAt t.mem (D + BitVec.ofNat 64 (n * c)) n = bytesAt s.mem (at' S (o + 32 * c)) n

/-- `copyOut a6 a0 a7 a5 s2 o n K`: the `K` strings of `n` bytes at
`scratch + o + 32c` copied to `D` (in `a0`, writable, at any address, apart
from `scratch`), `n` apart, through `a5`–`a7`. -/
theorem copyOut_post {o n : Nat} (hn0 : 0 < n) (hn : n ≤ 32) {s : State} {S D : Addr} (hS : s.gpr .s2 = S)
    (hD : s.gpr .a0 = D) (hw : (⟨S, 65536⟩ : Region) ∈ s.wr) (hfit : S.toNat + 65536 ≤ 2 ^ 64) :
    ∀ K, o + 32 * K ≤ 2048 → InRegions s.wr D (K * n) → D.toNat + K * n ≤ 2 ^ 64 →
      Region.Disjoint ⟨D, K * n⟩ ⟨S, 65536⟩ →
      WP isa (copyOut .a6 .a0 .a7 .a5 .s2 o n K) s (OutPost s S D o n K)
  | 0, _, _, _, _ => WP.block_nil ⟨Keep.refl _ _, by rw [Nat.mul_zero, BitVec.add_zero, hD], fun _ _ => rfl,
      fun c hc => absurd hc (by omega_using [])⟩
  | K + 1, ho, hout, hDf, hdis => by
    have hK : o + 32 * K ≤ 2048 := by omega_using [ho]
    have hKn : n * K + n = n * (K + 1) := (Nat.mul_succ _ _).symm
    have hKn' : K * n + n = (K + 1) * n := (Nat.succ_mul _ _).symm
    have hcm : n * K = K * n := Nat.mul_comm _ _
    have houtK : InRegions s.wr D (K * n) := by
      have := InRegions.sub hout (k := 0) (m := K * n) (by omega_using [hKn']); rwa [BitVec.add_zero] at this
    have hdisK : Region.Disjoint ⟨D, K * n⟩ ⟨S, 65536⟩ := hdis.sub_left (by
      have := Offset.sub_base D (d := 0) (n := K * n) (k := (K + 1) * n) (by omega_using [hKn'])
      rwa [BitVec.add_zero] at this)
    refine WP.seq (WP.mono (copyOut_post hn0 hn hS hD hw hfit K hK houtK (by omega_using [hDf, hKn']) hdisK)
      fun t ht => ?_)
    have gS : t.gpr .s2 = S := by rw [ht.keep.get .s2 (by decide), hS]
    refine WP.seq (wp_addi (imm := o + 32 * K) (by omega_using [ho]) fun t₁ u₁ =>
      wp_addi (imm := n) (by omega_using [hn]) fun t₂ u₂ => WP.block_nil ?_)
    have hA : t₂.gpr .a6 = at' S (o + 32 * K) := by rw [u₂.other .a6 (by decide), u₁.gpr, gS]
    have hD' : t₂.gpr .a0 = D + BitVec.ofNat 64 (n * K) := by
      rw [u₂.other .a0 (by decide), u₁.other .a0 (by decide), ht.a0]
    have hE : t₂.gpr .a7 = D + BitVec.ofNat 64 (n * K) + BitVec.ofNat 64 n := by
      rw [u₂.gpr, u₁.other .a0 (by decide), ht.a0]
    have hwt : (⟨S, 65536⟩ : Region) ∈ t₂.wr := by rw [u₂.wr, u₁.wr, ht.keep.wr]; exact hw
    have hsrc : ∀ {m : Mem} {c : Nat}, o + 32 * c + n ≤ 65536 → Frame [⟨D, K * n⟩] s.mem m →
        bytesAt m (at' S (o + 32 * c)) n = bytesAt s.mem (at' S (o + 32 * c)) n :=
      fun hc hf => bytesAt_frame hf (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (hdisK.symm.sub_left (Offset.sub_base S hc))) (by omega_using [hn])
    refine copyLoop_ok (by decide) (by decide) (by decide) (by decide) hn0 (by omega_using [hn]) hA hD' hE
      (by rw [u₂.rd, u₂.wr, u₁.rd, u₁.wr, ht.keep.rd, ht.keep.wr]; exact in_scr' hw (by omega_using [hK, hn]))
      (by rw [u₂.wr, u₁.wr, ht.keep.wr]; exact InRegions.sub hout (by omega_using [hKn', hcm]))
      ((hdis.sub_left (Offset.sub_base D (by omega_using [hKn', hcm]))).sub_right
        (Offset.sub_base S (by omega_using [hK, hn])))
      fun t' k' _ g₀ f' v' => ⟨((ht.keep.trans ((upd_only u₁).keep.trans (upd_only u₂).keep)).trans k').mono
        (by simp), by rw [g₀, addr_add, hKn], ?_, fun c hc => ?_⟩
    · rw [u₂.mem, u₁.mem] at f'
      refine (ht.frame.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩).trans
        (f'.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩)
      · simp only [List.mem_singleton] at hr; subst hr
        have := Offset.sub_base D (d := 0) (n := K * n) (k := (K + 1) * n) (by omega_using [hKn'])
        rwa [BitVec.add_zero] at this
      · simp only [List.mem_singleton] at hr; subst hr
        exact Offset.sub_base D (by omega_using [hKn', hcm])
    · rw [u₂.mem, u₁.mem] at f' v'
      by_cases e : c = K
      · subst e; rw [v', hsrc (by omega_using [hK, hn]) ht.frame]
      · have hc' : c < K := by omega_using [hc, e]
        have hnc : n * c + n ≤ n * K :=
          calc n * c + n = n * (c + 1) := (Nat.mul_succ _ _).symm
            _ ≤ n * K := Nat.mul_le_mul_left _ hc'
        rw [bytesAt_frame f' (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact Offset.disjoint D (.inl hnc) (by omega_using [hnc, hKn', hcm, hDf]) (by omega_using [hKn', hcm, hDf]))
          (by omega_using [hn])]
        exact ht.out c hc'

/-! ## Masked XORs and selections into a buffer at any address -/

/-- The `W` doublewords at `src + e` (8-byte aligned) XORed under the mask in
`m` into the `W` at `dst` (at any address), through `t6` (as `Fors.captureSk`
and `Tree.scanBody` have them). -/
def xorWordsU (dst src : Reg) (e : Nat) (m : Reg) (W : Nat) : List Instr :=
  (List.range W).flatMap fun w => (.load .d .t6 src (e + 8 * w) : Instr) :: xorMaskedU dst (8 * w) .t6 m

/-- The `W` doublewords at `src + e` put into the `W` at `dst` under the mask
in `m` (as `Wots.captureLane` has them). -/
def selWordsU (dst src : Reg) (e : Nat) (m : Reg) (W : Nat) : List Instr :=
  (List.range W).flatMap fun w => (.load .d .t6 src (e + 8 * w) : Instr) :: selMaskedU dst (8 * w) .t6 m

/-- The registers the masked blocks change. -/
abbrev tmpM : List Reg := [.t6, .a5, .a6, .a7]

/-- What the masked XOR of `len` bytes from `src` into `dst` does. -/
structure XorPost (s s' : State) (c : Bool) (dst src : Addr) (len : Nat) : Prop where
  keep : Keep tmpM s s'
  bytes : ∀ q < len, s'.mem (dst + BitVec.ofNat 64 q) =
    (if c then s.mem (src + BitVec.ofNat 64 q) else 0) ^^^ s.mem (dst + BitVec.ofNat 64 q)
  frame : Frame [⟨dst, len⟩] s.mem s'.mem

/-- What the masked copy of `len` bytes from `src` to `dst` does: the bytes
of `src` if `c`, and `dst`'s own otherwise. -/
structure SelPost (s s' : State) (c : Bool) (dst src : Addr) (len : Nat) : Prop where
  keep : Keep tmpM s s'
  bytes : ∀ q < len, s'.mem (dst + BitVec.ofNat 64 q) =
    if c then s.mem (src + BitVec.ofNat 64 q) else s.mem (dst + BitVec.ofNat 64 q)
  frame : Frame [⟨dst, len⟩] s.mem s'.mem

/-- The mask selects. -/
theorem sel (b : Bool) (lw sw : BitVec 64) :
    sw ^^^ ((lw ^^^ sw) &&& (if b then BitVec.allOnes 64 else 0)) = if b then lw else sw := by
  cases b
  · simp
  · simp only [ite_true, BitVec.and_allOnes]
    rw [BitVec.xor_comm lw sw, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem and_mask (v : BitVec 64) (b : Bool) :
    v &&& (if b then BitVec.allOnes 64 else 0) = if b then v else 0 := by
  cases b
  · exact BitVec.and_zero
  · exact BitVec.and_allOnes

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- What both masked blocks need of their operands. -/
structure MaskOk (s : State) (dst src m : Reg) (e W : Nat) (c : Bool) : Prop where
  hd : dst ∉ tmpM
  hs : src ∉ tmpM
  hm : m ∉ tmpM
  mask : s.gpr m = if c then BitVec.allOnes 64 else 0
  he : e + 8 * W ≤ 2048
  hW : 8 * W ≤ 2048
  hal : (s.gpr src + BitVec.ofNat 64 e).toNat % 8 = 0
  c : CopyOk s (s.gpr src + BitVec.ofNat 64 e) (s.gpr dst) W

private theorem ne_of_nm {r : Reg} (h : r ∉ tmpM) : r ≠ .t6 ∧ r ≠ .a5 ∧ r ≠ .a6 ∧ r ≠ .a7 :=
  ⟨fun e => h (e ▸ by simp), fun e => h (e ▸ by simp), fun e => h (e ▸ by simp), fun e => h (e ▸ by simp)⟩

/-- `xorWordsU dst src e m W`: the `8W` bytes at `src + e` XORed, under the
mask `c` in `m`, into the `8W` bytes at `dst`; only `t6`, `a5`–`a7` change. -/
theorem xorWordsU_ok {dst src m : Reg} {e W : Nat} {c : Bool} (h : MaskOk s dst src m e W c)
    (k : ∀ s', XorPost s s' c (s.gpr dst) (s.gpr src + BitVec.ofNat 64 e) (8 * W) → WP isa (.block is) s' Q) :
    WP isa (.block (xorWordsU dst src e m W ++ is)) s Q := by
  obtain ⟨d6, d5, d6', d7⟩ := ne_of_nm h.hd
  obtain ⟨s6, -, -, -⟩ := ne_of_nm h.hs
  obtain ⟨m6, m5, -, -⟩ := ne_of_nm h.hm
  rw [xorWordsU, WP.block_append_iff]
  refine WP.mono (words_steps (Rs := tmpM)
    (fun q => (if c then s.mem (s.gpr src + BitVec.ofNat 64 e + BitVec.ofNat 64 q) else 0) ^^^
      s.mem (s.gpr dst + BitVec.ofNat 64 q)) h.c.hw fun j hj st k₁ f₁ u₁ => ?_)
    fun s' ⟨k₁, f₁, b₁⟩ => k s' ⟨k₁, b₁, f₁⟩
  have gs : st.gpr src = s.gpr src := k₁.get src h.hs
  have gd : st.gpr dst = s.gpr dst := k₁.get dst h.hd
  have gm : st.gpr m = s.gpr m := k₁.get m h.hm
  have inD : InRegions s.wr (s.gpr dst + BitVec.ofNat 64 (8 * j)) 8 := InRegions.sub h.c.hout (by omega_using [hj])
  refine wp_ldo (a := s.gpr src + BitVec.ofNat 64 e + BitVec.ofNat 64 (8 * j)) (by omega_using [h.he, hj])
    (by rw [gs, addr_add]) (al8_add h.hal j)
    (by rw [k₁.rd, k₁.wr]; exact InRegions.sub h.c.hin (by omega_using [hj])) fun s₁ o₁ e₁ => ?_
  simp only [xorMaskedU, List.append_assoc, List.cons_append, List.nil_append]
  refine wp_and fun s₂ u₂ => ?_
  have g₂ : s₂.gpr dst = s.gpr dst := by rw [u₂.other dst d6, o₁.get dst (by simpa using d6), gd]
  rw [WP.block_append_iff]
  refine WP.mono (Words64.loadLE64_ok (s := s₂) (d := .a5) (tmp := .a6) (tmp2 := .a7) (n := dst) (off := 8 * j)
    d5.symm d6'.symm (by decide) d7.symm (by decide) (by decide) (by omega_using [h.hW, hj])
    (by rw [g₂, u₂.rd, u₂.wr, o₁.rd, o₁.wr, k₁.rd, k₁.wr]; exact InRegions.rdwr inD)) fun s₃ u₃ => ?_
  refine wp_xor fun s₄ u₄ => ?_
  have g₄ : s₄.gpr dst = s.gpr dst := by rw [u₄.other dst d5, u₃.other dst d5 d6' d7, g₂]
  refine WP.mono (Words64.storeLE64_ok (s := s₄) (v := .a5) (tmp := .a6) (tmp2 := .a7) (n := dst) (off := 8 * j)
    (by decide) d6'.symm (by decide) d7.symm (by omega_using [h.hW, hj])
    (by rw [g₄, u₄.wr, u₃.wr, u₂.wr, o₁.wr, k₁.wr]; exact inD)) fun s₅ ⟨g₅, m₅, r₅, w₅, p₅⟩ => ⟨?_, s₄.gpr .a5, ?_, ?_⟩
  · refine ⟨fun r hr => ?_, ?_, ?_, ?_⟩
    · obtain ⟨r6, r5, r6', r7⟩ := ne_of_nm hr
      rw [g₅ r r6' r7, u₄.other r r5, u₃.other r r5 r6' r7, u₂.other r r6, o₁.get r (by simpa using r6)]
    · rw [r₅, u₄.rd, u₃.rd, u₂.rd, o₁.rd]
    · rw [w₅, u₄.wr, u₃.wr, u₂.wr, o₁.wr]
    · rw [p₅, u₄.sp, u₃.sp, u₂.sp, o₁.sp]
  · rw [m₅, g₄, u₄.mem, u₃.mem, u₂.mem, o₁.mem]
  · intro r hr
    have hD : st.mem (s.gpr dst + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 r) =
        s.mem (s.gpr dst + BitVec.ofNat 64 (8 * j + r)) := by
      rw [addr_add]; exact u₁ _ (by omega_using []) (by omega_using [hr, hj])
    have hL : st.mem (s.gpr src + BitVec.ofNat 64 e + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 r) =
        s.mem (s.gpr src + BitVec.ofNat 64 e + BitVec.ofNat 64 (8 * j + r)) := by
      rw [addr_add (s.gpr src + BitVec.ofNat 64 e)]
      exact src_byte f₁ h.c.hdis h.c.hw (by omega_using [hr, hj])
    rw [u₄.gpr, u₃.gpr, u₃.other .t6 (by decide) (by decide) (by decide), u₂.gpr, o₁.get m (by simpa using m6),
      gm, h.mask, e₁, and_mask, u₂.mem, o₁.mem, g₂, BitVec.extractLsb'_xor, byte_readW64 _ _ hr, hD]
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show ((0 : BitVec 64).extractLsb' (8 * r) 8) = 0 from BitVec.eq_of_toNat_eq (by simp), BitVec.xor_comm]
    · simp only [↓reduceIte]
      rw [byte_readW64 _ _ hr, hL, BitVec.xor_comm]

/-- `selWordsU dst src e m W`: the `8W` bytes at `src + e` put, under the
mask `c` in `m`, into the `8W` bytes at `dst`; only `t6`, `a5`–`a7` change. -/
theorem selWordsU_ok {dst src m : Reg} {e W : Nat} {c : Bool} (h : MaskOk s dst src m e W c)
    (k : ∀ s', SelPost s s' c (s.gpr dst) (s.gpr src + BitVec.ofNat 64 e) (8 * W) → WP isa (.block is) s' Q) :
    WP isa (.block (selWordsU dst src e m W ++ is)) s Q := by
  obtain ⟨d6, d5, d6', d7⟩ := ne_of_nm h.hd
  obtain ⟨m6, m5, -, -⟩ := ne_of_nm h.hm
  rw [selWordsU, WP.block_append_iff]
  refine WP.mono (words_steps (Rs := tmpM)
    (fun q => if c then s.mem (s.gpr src + BitVec.ofNat 64 e + BitVec.ofNat 64 q) else
      s.mem (s.gpr dst + BitVec.ofNat 64 q)) h.c.hw fun j hj st k₁ f₁ u₁ => ?_)
    fun s' ⟨k₁, f₁, b₁⟩ => k s' ⟨k₁, b₁, f₁⟩
  have gs : st.gpr src = s.gpr src := k₁.get src h.hs
  have gd : st.gpr dst = s.gpr dst := k₁.get dst h.hd
  have gm : st.gpr m = s.gpr m := k₁.get m h.hm
  have inD : InRegions s.wr (s.gpr dst + BitVec.ofNat 64 (8 * j)) 8 := InRegions.sub h.c.hout (by omega_using [hj])
  refine wp_ldo (a := s.gpr src + BitVec.ofNat 64 e + BitVec.ofNat 64 (8 * j)) (by omega_using [h.he, hj])
    (by rw [gs, addr_add]) (al8_add h.hal j)
    (by rw [k₁.rd, k₁.wr]; exact InRegions.sub h.c.hin (by omega_using [hj])) fun s₁ o₁ e₁ => ?_
  simp only [selMaskedU, List.append_assoc, List.cons_append, List.nil_append]
  have g₁ : s₁.gpr dst = s.gpr dst := by rw [o₁.get dst (by simpa using d6), gd]
  rw [WP.block_append_iff]
  refine WP.mono (Words64.loadLE64_ok (s := s₁) (d := .a5) (tmp := .a6) (tmp2 := .a7) (n := dst) (off := 8 * j)
    d5.symm d6'.symm (by decide) d7.symm (by decide) (by decide) (by omega_using [h.hW, hj])
    (by rw [g₁, o₁.rd, o₁.wr, k₁.rd, k₁.wr]; exact InRegions.rdwr inD)) fun s₂ u₂ => ?_
  refine wp_xor fun s₃ u₃ => wp_and fun s₄ u₄ => wp_xor fun s₅ u₅ => ?_
  have g₅ : s₅.gpr dst = s.gpr dst := by
    rw [u₅.other dst d5, u₄.other dst d6, u₃.other dst d6, u₂.other dst d5 d6' d7, g₁]
  refine WP.mono (Words64.storeLE64_ok (s := s₅) (v := .a5) (tmp := .a6) (tmp2 := .a7) (n := dst) (off := 8 * j)
    (by decide) d6'.symm (by decide) d7.symm (by omega_using [h.hW, hj])
    (by rw [g₅, u₅.wr, u₄.wr, u₃.wr, u₂.wr, o₁.wr, k₁.wr]; exact inD)) fun s₆ ⟨g₆, m₆, r₆, w₆, p₆⟩ =>
      ⟨?_, s₅.gpr .a5, ?_, ?_⟩
  · refine ⟨fun r hr => ?_, ?_, ?_, ?_⟩
    · obtain ⟨r6, r5, r6', r7⟩ := ne_of_nm hr
      rw [g₆ r r6' r7, u₅.other r r5, u₄.other r r6, u₃.other r r6, u₂.other r r5 r6' r7,
        o₁.get r (by simpa using r6)]
    · rw [r₆, u₅.rd, u₄.rd, u₃.rd, u₂.rd, o₁.rd]
    · rw [w₆, u₅.wr, u₄.wr, u₃.wr, u₂.wr, o₁.wr]
    · rw [p₆, u₅.sp, u₄.sp, u₃.sp, u₂.sp, o₁.sp]
  · rw [m₆, g₅, u₅.mem, u₄.mem, u₃.mem, u₂.mem, o₁.mem]
  · intro r hr
    have hD : st.mem (s.gpr dst + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 r) =
        s.mem (s.gpr dst + BitVec.ofNat 64 (8 * j + r)) := by
      rw [addr_add]; exact u₁ _ (by omega_using []) (by omega_using [hr, hj])
    have hL : st.mem (s.gpr src + BitVec.ofNat 64 e + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 r) =
        s.mem (s.gpr src + BitVec.ofNat 64 e + BitVec.ofNat 64 (8 * j + r)) := by
      rw [addr_add (s.gpr src + BitVec.ofNat 64 e)]
      exact src_byte f₁ h.c.hdis h.c.hw (by omega_using [hr, hj])
    have a5₄ : s₄.gpr .a5 = s₂.gpr .a5 := by rw [u₄.other .a5 (by decide), u₃.other .a5 (by decide)]
    rw [u₅.gpr, u₄.gpr, a5₄, u₃.gpr, u₃.other m m6, u₂.other m m5 (by
        intro e; exact (ne_of_nm h.hm).2.2.1 e) (by intro e; exact (ne_of_nm h.hm).2.2.2 e),
      o₁.get m (by simpa using m6), gm, h.mask, u₂.other .t6 (by decide) (by decide) (by decide), u₂.gpr, o₁.mem,
      g₁, sel]
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [byte_readW64 _ _ hr, hD]
    · simp only [↓reduceIte]
      rw [e₁, byte_readW64 _ _ hr, hL]
end

end VG.Proof.SlhDsa.RISCV64.Blocks
