module

public import VerifiedGarbage.Proof.Framework.X86.Wp
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Spec.SlhDsa
public import VerifiedGarbage.Impl.SlhDsa.X86.Layout
public import VerifiedGarbage.Proof.SlhDsa.X86.Contracts
public import VerifiedGarbage.Proof.MlKem.X86.Leaf
public import VerifiedGarbage.Proof.SlhDsa.Fld
public import VerifiedGarbage.Impl.SlhDsa.X86.Wots
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86.Reduce
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.Framework.OffsetBelow
import VerifiedGarbage.Proof.SlhDsa.Lemmas

-- separate module: the correctness of the blocks, which import neither the taint analysis's checks
-- (`WotsTaint`) nor the code of the other functions (`Impl/SlhDsa/X86/Shake.lean`), as `WotsCT` does.

/-!
# SLH-DSA on x86 (32-bit): `wotsLeaves4` is correct

`wotsLeaves4(kp, sig, idx)` (`Impl/SlhDsa/X86/Wots.lean`), from a state
satisfying `wots4Contract`'s precondition, block by block between its calls
of `thash4`: the blocks of 32-bit code it is built of (`setField_ok`,
`copyWords_ok`, `selWords_ok`, `mask_eq`, `mulN_ok`), what holds at every
point of the leaf's body (`Base`), the setup of the lanes' addresses, a
chain of the four lanes and its steps, with the masked capture of the
signature, the public keys, and the contract's postcondition from what holds
at the end of the body (`post_ok`). `WotsCT` puts them together with the
calls, as pieces that are also constant time.
-/

@[expose] public section

/-! ## The blocks of `wotsLeaves4`

What each straight-line piece of `wotsLeaves4`
(`Impl/SlhDsa/X86/Wots.lean`) does, as the bytes it writes (`bytesAt`) and
the range it changes (`Frame`): a field of an address (`setField`,
`setFieldR`: its value's four bytes big-endian, as `toByte` writes them), a
copy of words (`copyWords`), the masked copy of a lane's value into the
signature (`selWords`, with the mask of `captureLane`, `mask_eq`), and the
multiplication by `n` (`mulN`). Each is stated over the addresses the
caller gives for its operands, so that it never unfolds the arithmetic of
32-bit pointers.
-/

namespace VG.Proof.SlhDsa.X86.Wots4

open VG VG.X86 VG.X86.Wp
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (setField setFieldR copyWords mulN at_)

/-! ## Single instructions -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `movzx d, byte [b + o]` -/
theorem wp_movzx8 {d b : Reg} {B : BitVec 32} {o : Nat} (hb : s.gpr b = B)
    (hin : InRegions (s.rd ++ s.wr) (addr B o) 1)
    (k : ∀ s', Upd s s' d ((s.mem (addr B o)).setWidth 32) → WP isa (.block is) s' Q) :
    WP isa (.block (.movzx8 d ⟨b, o⟩ :: is)) s Q :=
  cons (s' := s.setReg d _) (by simp [reduceExec, State.load8, ea_mk, hb, hin]) (k _ (Upd.setReg _ _ _))

end

/-! ## Bytes of 32-bit words -/

/-- Byte `d` of a value after `bswap` is its byte `3 - d`. -/
theorem bswap_byte (x : BitVec 32) : ∀ d < 4, (bswap x).extractLsb' (8 * d) 8 = x.extractLsb' (8 * (3 - d)) 8 := by
  intro d hd
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega_using [hd]
  rcases this with rfl | rfl | rfl | rfl <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [bswap, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega_using [hi]
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Byte `d` of `toByte x 4`: byte `3 - d` of `x`. -/
theorem toByte4_getD (x : BitVec 32) {d : Nat} (hd : d < 4) :
    (Spec.SlhDsa.toByte x.toNat 4).getD d 0 = x.extractLsb' (8 * (3 - d)) 8 := by
  simp only [Spec.SlhDsa.toByte, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hd,
    Option.map_some, Option.getD_some]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [show (256 : Nat) ^ (4 - 1 - d) = 2 ^ (8 * (3 - d)) by rw [Nat.pow_mul]]

/-- The bytes of `bswap v`, little-endian: `v`'s, big-endian. -/
theorem bswap_bytes (v : Nat) (hv : v < 2 ^ 32) :
    ((List.range 4).map fun d => (bswap (BitVec.ofNat 32 v)).extractLsb' (8 * d) 8) = Spec.SlhDsa.toByte v 4 := by
  apply List.ext_getElem (by simp [Spec.SlhDsa.toByte])
  intro d h₁ _
  simp only [List.length_map, List.length_range] at h₁
  have e := toByte4_getD (BitVec.ofNat 32 v) (d := d) h₁
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at e
  rw [List.getElem_map, List.getElem_range, bswap_byte _ _ h₁, ← e,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [Spec.SlhDsa.toByte]; omega_using [h₁]),
    Option.getD_some]

/-- Byte `i < 4` of a doubleword store. -/
theorem writeW32_byte (m : Mem) (a : Addr) (v : BitVec 32) {i : Nat} (hi : i < 4) :
    m.writeW a v (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  rw [Mem.readW_byte (m.writeW a v) a hi, Mem.readW_writeW_self32]

/-- A byte outside a doubleword store. -/
theorem writeW32_out (m : Mem) (a : Addr) (v : BitVec 32) {x : Addr} (hx : ¬ (x - a).toNat < 4) :
    m.writeW a v x = m x := by
  simp only [Mem.writeW, Mem.write, Nat.reduceDiv]
  exact ite_eq_right hx

theorem bytesAt_writeW32 (m : Mem) (a : Addr) (v : BitVec 32) :
    bytesAt (m.writeW a v) a 4 = (List.range 4).map fun d => v.extractLsb' (8 * d) 8 := by
  simp only [bytesAt]
  exact List.map_congr_left fun d hd => writeW32_byte _ _ _ (List.mem_range.mp hd)

/-- A doubleword store's frame. -/
theorem frame_writeW32 (m : Mem) (a : Addr) (v : BitVec 32) : Frame [⟨a, 4⟩] m (m.writeW a v) :=
  (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (by
    simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; decide)

/-! ## Fields of an address -/

/-- What a store of `bswap x` (as `setField` and `setFieldR` make it) does. -/
structure FieldPost (s s' : State) (a : Addr) (v : Nat) : Prop where
  gpr : ∀ r, r ≠ .eax → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  bytes : bytesAt s'.mem a 4 = Spec.SlhDsa.toByte v 4
  frame : Frame [⟨a, 4⟩] s.mem s'.mem

variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `setField b d v`: the field at `b + d` set to `v` (below `2³²`). -/
theorem setField_ok {b : Reg} (hb : b ≠ .eax) {B : BitVec 32} (hB : s.gpr b = B) {d v : Nat} (hv : v < 2 ^ 32)
    (hin : InRegions s.wr (addr B d) 4)
    (k : ∀ s', FieldPost s s' (addr B d) v → WP isa (.block is) s' Q) :
    WP isa (.block (setField b d v ++ is)) s Q := by
  simp only [setField, at_, List.cons_append, List.nil_append]
  refine wp_movi fun s₁ u₁ => wp_bswap fun s₂ u₂ => ?_
  refine wp_stm (B := B) (by rw [u₂.other _ hb, u₁.other _ hb, hB]) (by rw [u₂.wr, u₁.wr]; exact hin)
    fun s₃ u₃ => k s₃ ?_
  have hx : s₂.gpr .eax = bswap (BitVec.ofNat 32 v) := by rw [u₂.gpr, u₁.gpr]
  refine ⟨fun r h => by rw [u₃.gpr, u₂.other _ h, u₁.other _ h], by rw [u₃.rd, u₂.rd, u₁.rd],
    by rw [u₃.wr, u₂.wr, u₁.wr], ?_, ?_⟩
  · rw [u₃.mem, hx, u₂.mem, u₁.mem, bytesAt_writeW32, bswap_bytes v hv]
  · rw [u₃.mem, u₂.mem, u₁.mem]; exact frame_writeW32 _ _ _

/-- `setFieldR b d r`: the field at `b + d` set to the register `r`. -/
theorem setFieldR_ok {b r : Reg} (hb : b ≠ .eax) {B : BitVec 32} (hB : s.gpr b = B) {d : Nat}
    (hin : InRegions s.wr (addr B d) 4)
    (k : ∀ s', FieldPost s s' (addr B d) (s.gpr r).toNat → WP isa (.block is) s' Q) :
    WP isa (.block (setFieldR b d r ++ is)) s Q := by
  simp only [setFieldR, at_, List.cons_append, List.nil_append]
  refine wp_mov fun s₁ u₁ => wp_bswap fun s₂ u₂ => ?_
  refine wp_stm (B := B) (by rw [u₂.other _ hb, u₁.other _ hb, hB]) (by rw [u₂.wr, u₁.wr]; exact hin)
    fun s₃ u₃ => k s₃ ?_
  have hx : s₂.gpr .eax = bswap (BitVec.ofNat 32 (s.gpr r).toNat) := by rw [u₂.gpr, u₁.gpr, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]
  refine ⟨fun r h => by rw [u₃.gpr, u₂.other _ h, u₁.other _ h], by rw [u₃.rd, u₂.rd, u₁.rd],
    by rw [u₃.wr, u₂.wr, u₁.wr], ?_, ?_⟩
  · rw [u₃.mem, hx, u₂.mem, u₁.mem, bytesAt_writeW32, bswap_bytes _ (s.gpr r).isLt]
  · rw [u₃.mem, u₂.mem, u₁.mem]; exact frame_writeW32 _ _ _

/-! ## Copies -/

/-- What a copy of `len` bytes from `src` to `dst` does. -/
structure CopyPost (s s' : State) (dst src : Addr) (len : Nat) : Prop where
  gpr : ∀ r, r ≠ .eax → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  bytes : ∀ q < len, s'.mem (dst + BitVec.ofNat 64 q) = s.mem (src + BitVec.ofNat 64 q)
  frame : Frame [⟨dst, len⟩] s.mem s'.mem

theorem copyWords_succ (t : Reg) (d₂ : Nat) (src : Reg) (d₁ j : Nat) :
    copyWords t d₂ src d₁ (j + 1) = copyWords t d₂ src d₁ j ++
      ([.mov .eax (.mem (at_ src (d₁ + 4 * j))), .store (at_ t (d₂ + 4 * j)) .eax] : List Instr) := by
  simp [copyWords, List.range_succ, List.flatMap_append]

/-- `copyWords t d₂ src d₁ w`: the `4 w` bytes at `src + d₁` (the address
`S`) copied to `t + d₂` (the address `D`). -/
theorem copyWords_ok {t src : Reg} (ht : t ≠ .eax) (hs : src ≠ .eax) {T Sr : BitVec 32} (hT : s.gpr t = T)
    (hS : s.gpr src = Sr) {d₂ d₁ w : Nat} {D A : Addr}
    (hD : ∀ j < w, addr T (d₂ + 4 * j) = D + BitVec.ofNat 64 (4 * j))
    (hA : ∀ j < w, addr Sr (d₁ + 4 * j) = A + BitVec.ofNat 64 (4 * j))
    (hdst : ∀ j < w, InRegions s.wr (D + BitVec.ofNat 64 (4 * j)) 4)
    (hsrc : ∀ j < w, InRegions (s.rd ++ s.wr) (A + BitVec.ofNat 64 (4 * j)) 4)
    (hdis : Region.Disjoint ⟨D, 4 * w⟩ ⟨A, 4 * w⟩) (hw : 4 * w ≤ 2 ^ 32) :
    WP isa (.block (copyWords t d₂ src d₁ w)) s (fun s' => CopyPost s s' D A (4 * w)) := by
  suffices h : ∀ j ≤ w, WP isa (.block (copyWords t d₂ src d₁ j)) s (fun s' => CopyPost s s' D A (4 * j)) from
    h w (Nat.le_refl _)
  intro j
  induction j with
  | zero =>
    intro _
    exact WP.block_nil ⟨fun _ _ => rfl, rfl, rfl, fun q hq => absurd hq (by omega_using []), by
      simpa using Frame.refl [⟨D, 0⟩] s.mem⟩
  | succ j ih =>
    intro hj
    rw [copyWords_succ]
    refine WP.block_append (WP.mono (ih (by omega_using [hj])) fun s₁ c₁ => ?_)
    simp only [at_]
    refine wp_ldm (B := Sr) (by rw [c₁.gpr _ hs, hS]) (by rw [c₁.rd, c₁.wr, hA j (by omega_using [hj])]; exact hsrc j (by omega_using [hj]))
      fun s₂ u₂ => ?_
    refine wp_stm (B := T) (by rw [u₂.other _ ht, c₁.gpr _ ht, hT])
      (by rw [u₂.wr, c₁.wr, hD j (by omega_using [hj])]; exact hdst j (by omega_using [hj])) fun s₃ u₃ =>
      WP.block_nil ?_
    rw [hA j (by omega_using [hj])] at u₂
    rw [hD j (by omega_using [hj])] at u₃
    have hsrcb : ∀ q < 4 * (j + 1), s₁.mem (A + BitVec.ofNat 64 q) = s.mem (A + BitVec.ofNat 64 q) := fun q hq =>
      c₁.frame.bytes (R := ⟨A, 4 * w⟩) (by
        intro r hr; simp only [List.mem_singleton] at hr; subst hr
        exact (hdis.symm).sub_right (Region.sub_prefix (by omega_using [hj]))) (by show 4 * w ≤ 2 ^ 64; omega_using [hw])
        (by show q < 4 * w; omega_using [hq, hj])
    refine ⟨fun r h => by rw [u₃.gpr, u₂.other _ h, c₁.gpr _ h], by rw [u₃.rd, u₂.rd, c₁.rd],
      by rw [u₃.wr, u₂.wr, c₁.wr], fun q hq => ?_, ?_⟩
    · rw [u₃.mem, u₂.gpr, u₂.mem]
      by_cases c : q < 4 * j
      · rw [writeW32_out _ _ _ (by
            rw [Offset.sub_toNat' _ (by omega_using [hw, hj]) (by omega_using [hw, hj, hq])]
            split <;> rename_i hh <;> omega_using [c, hh, hw, hj, hq]), c₁.bytes q c]
      · rw [show D + BitVec.ofNat 64 q = D + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 (q - 4 * j) by
            rw [Offset.add_add, show 4 * j + (q - 4 * j) = q by omega_using [c]],
          writeW32_byte _ _ _ (by omega_using [hq, c]), ← Mem.readW_byte _ _ (by omega_using [hq, c]),
          Offset.add_add, show 4 * j + (q - 4 * j) = q by omega_using [c], hsrcb q hq]
    · rw [u₃.mem, u₂.mem]
      refine Frame.writeW (c₁.frame.sub fun r hr => ⟨_, List.mem_singleton_self _, by
        simp only [List.mem_singleton] at hr; subst hr; exact Region.sub_prefix (by omega_using [])⟩)
        (List.mem_singleton_self _) _ ?_
      exact Offset.contains_base _ (by omega_using []) (by omega_using [hw, hj])

/-! ## Masked copies -/

/-- The mask selects. -/
theorem sel (b : Bool) (lw sw : BitVec 32) :
    ((lw ^^^ sw) &&& (if b then BitVec.allOnes 32 else 0)) ^^^ sw = if b then lw else sw := by
  cases b
  · simp
  · simp only [ite_true, BitVec.and_allOnes]
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- What the masked copy from `src` to `dst` does, for `len` bytes: the
bytes of `src` if `b`, and `dst`'s own otherwise. -/
structure SelPost (s s' : State) (b : Bool) (dst src : Addr) (len : Nat) : Prop where
  gpr : ∀ r, r ≠ .eax → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  bytes : ∀ q < len, s'.mem (dst + BitVec.ofNat 64 q) =
    if b then s.mem (src + BitVec.ofNat 64 q) else s.mem (dst + BitVec.ofNat 64 q)
  frame : Frame [⟨dst, len⟩] s.mem s'.mem

/-- The masked copy of word `w` of `captureLane`, with the mask in `ecx`. -/
def selWord (dst src : Reg) (d₁ w : Nat) : List Instr :=
  [.mov .eax (.mem (at_ src (d₁ + 4 * w))), .alu .xor .eax (.mem (at_ dst (4 * w))),
    .alu .and .eax (.reg .ecx), .alu .xor .eax (.mem (at_ dst (4 * w))), .store (at_ dst (4 * w)) .eax]

theorem selWords_ok {dst src : Reg} (hd : dst ≠ .eax) (hs : src ≠ .eax) {T Sr : BitVec 32} (hT : s.gpr dst = T)
    (hS : s.gpr src = Sr) {b : Bool} (hm : s.gpr .ecx = if b then BitVec.allOnes 32 else 0) {d₁ w : Nat}
    {D A : Addr}
    (hD : ∀ j < w, addr T (4 * j) = D + BitVec.ofNat 64 (4 * j))
    (hA : ∀ j < w, addr Sr (d₁ + 4 * j) = A + BitVec.ofNat 64 (4 * j))
    (hdst : ∀ j < w, InRegions s.wr (D + BitVec.ofNat 64 (4 * j)) 4)
    (hsrc : ∀ j < w, InRegions (s.rd ++ s.wr) (A + BitVec.ofNat 64 (4 * j)) 4)
    (hdis : Region.Disjoint ⟨D, 4 * w⟩ ⟨A, 4 * w⟩) (hw : 4 * w ≤ 2 ^ 32) :
    WP isa (.block ((List.range w).flatMap (selWord dst src d₁))) s (fun s' => SelPost s s' b D A (4 * w)) := by
  suffices h : ∀ j ≤ w, WP isa (.block ((List.range j).flatMap (selWord dst src d₁))) s
      (fun s' => SelPost s s' b D A (4 * j)) from h w (Nat.le_refl _)
  intro j
  induction j with
  | zero =>
    intro _
    exact WP.block_nil ⟨fun _ _ => rfl, rfl, rfl, fun q hq => absurd hq (by omega_using []), by
      simpa using Frame.refl [⟨D, 0⟩] s.mem⟩
  | succ j ih =>
    intro hj
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega_using [hj])) fun s₁ c₁ => ?_)
    have hdj := hD j (by omega_using [hj])
    have haj := hA j (by omega_using [hj])
    have hinD : InRegions (s₁.rd ++ s₁.wr) (D + BitVec.ofNat 64 (4 * j)) 4 := by
      rw [c₁.rd, c₁.wr]; obtain ⟨r, h₁, h₂⟩ := hdst j (by omega_using [hj])
      exact ⟨r, List.mem_append_right _ h₁, h₂⟩
    simp only [selWord, at_]
    refine wp_ldm (B := Sr) (by rw [c₁.gpr _ hs, hS]) (by rw [c₁.rd, c₁.wr, haj]; exact hsrc j (by omega_using [hj]))
      fun s₂ u₂ => ?_
    refine wp_xorm (B := T) (by rw [u₂.other _ hd, c₁.gpr _ hd, hT]) (by rw [u₂.rd, u₂.wr, hdj]; exact hinD)
      fun s₃ u₃ => wp_and fun s₄ u₄ => ?_
    refine wp_xorm (B := T) (by rw [u₄.other _ hd, u₃.other _ hd, u₂.other _ hd, c₁.gpr _ hd, hT])
      (by rw [u₄.rd, u₄.wr, u₃.rd, u₃.wr, u₂.rd, u₂.wr, hdj]; exact hinD) fun s₅ u₅ => ?_
    refine wp_stm (B := T) (by rw [u₅.other _ hd, u₄.other _ hd, u₃.other _ hd, u₂.other _ hd, c₁.gpr _ hd, hT])
      (by rw [u₅.wr, u₄.wr, u₃.wr, u₂.wr, c₁.wr, hdj]; exact hdst j (by omega_using [hj])) fun s₆ u₆ =>
      WP.block_nil ?_
    rw [haj] at u₂
    rw [hdj] at u₃ u₅ u₆
    have hv : s₅.gpr .eax = if b then s₁.mem.readW (A + BitVec.ofNat 64 (4 * j)) 32
        else s₁.mem.readW (D + BitVec.ofNat 64 (4 * j)) 32 := by
      have e3 : s₃.mem = s₁.mem := by rw [u₃.mem, u₂.mem]
      have e4 : s₄.mem = s₁.mem := by rw [u₄.mem, e3]
      have c3 : s₃.gpr .ecx = if b then BitVec.allOnes 32 else 0 := by
        rw [u₃.other _ (by decide), u₂.other _ (by decide), c₁.gpr _ (by decide), hm]
      rw [u₅.gpr, u₄.gpr, u₃.gpr, u₂.gpr, e4, u₂.mem, c3, sel]
    have hsrcb : ∀ q < 4 * (j + 1), s₁.mem (A + BitVec.ofNat 64 q) = s.mem (A + BitVec.ofNat 64 q) := fun q hq =>
      c₁.frame.bytes (R := ⟨A, 4 * w⟩) (by
        intro r hr; simp only [List.mem_singleton] at hr; subst hr
        exact (hdis.symm).sub_right (Region.sub_prefix (by omega_using [hj]))) (by show 4 * w ≤ 2 ^ 64; omega_using [hw])
        (by show q < 4 * w; omega_using [hq, hj])
    have hdstb : ∀ q, 4 * j ≤ q → q < 4 * (j + 1) → s₁.mem (D + BitVec.ofNat 64 q) = s.mem (D + BitVec.ofNat 64 q) := by
      intro q h₁ h₂
      have e := c₁.frame.bytes (R := ⟨D + BitVec.ofNat 64 (4 * j), 4⟩) (by
        intro r hr; simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint_base _ (by omega_using []) (by omega_using [hw, hj])) (by show 4 ≤ 2 ^ 64; decide)
        (i := q - 4 * j) (by show q - 4 * j < 4; omega_using [h₂])
      rwa [Offset.add_add, show 4 * j + (q - 4 * j) = q by omega_using [h₁]] at e
    refine ⟨fun r h => by
        rw [u₆.gpr, u₅.other _ h, u₄.other _ h, u₃.other _ h, u₂.other _ h, c₁.gpr _ h],
      by rw [u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, c₁.rd],
      by rw [u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, c₁.wr], fun q hq => ?_, ?_⟩
    · have hm₅ : s₅.mem = s₁.mem := by rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem]
      rw [u₆.mem, hm₅]
      by_cases c : q < 4 * j
      · rw [writeW32_out _ _ _ (by
            rw [Offset.sub_toNat' _ (by omega_using [hw, hj]) (by omega_using [hw, hj, hq])]
            split <;> rename_i hh <;> omega_using [c, hh, hw, hj, hq]), c₁.bytes q c]
      · rw [show D + BitVec.ofNat 64 q = D + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 (q - 4 * j) by
            rw [Offset.add_add, show 4 * j + (q - 4 * j) = q by omega_using [c]],
          writeW32_byte _ _ _ (by omega_using [hq, c]), hv]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← Mem.readW_byte _ _ (by omega_using [hq, c]), Offset.add_add,
            show 4 * j + (q - 4 * j) = q by omega_using [c], hdstb q (by omega_using [c]) hq]
        · simp only [↓reduceIte]
          rw [← Mem.readW_byte _ _ (by omega_using [hq, c]), Offset.add_add,
            show 4 * j + (q - 4 * j) = q by omega_using [c], hsrcb q hq]
    · rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem]
      refine Frame.writeW (c₁.frame.sub fun r hr => ⟨_, List.mem_singleton_self _, by
        simp only [List.mem_singleton] at hr; subst hr; exact Region.sub_prefix (by omega_using [])⟩)
        (List.mem_singleton_self _) _ ?_
      exact Offset.contains_base _ (by omega_using []) (by omega_using [hw, hj])

/-- The mask of `captureLane`: all ones exactly if `A = B` and `C = E`, for
values below `2³¹`, whose difference's sign bit tells zero apart. -/
theorem mask_eq {A B C E : BitVec 32} (hA : A.toNat < 2 ^ 31) (hB : B.toNat < 2 ^ 31) (hC : C.toNat < 2 ^ 31)
    (hE : E.toNat < 2 ^ 31) :
    (0 : BitVec 32) - ((((A ^^^ B) ||| (C ^^^ E)) - 1) >>> 31) = if A = B ∧ C = E then BitVec.allOnes 32 else 0 := by
  by_cases h : A = B ∧ C = E
  · rw [h.1, h.2, BitVec.xor_self, BitVec.xor_self, BitVec.or_self]; simp only [and_self, ↓reduceIte]; decide
  · simp only [h, ↓reduceIte]
    have hx : ((A ^^^ B) ||| (C ^^^ E)).toNat < 2 ^ 31 := by
      rw [BitVec.toNat_or, BitVec.toNat_xor, BitVec.toNat_xor]
      exact Nat.or_lt_two_pow (Nat.xor_lt_two_pow hA hB) (Nat.xor_lt_two_pow hC hE)
    have h0 : ((A ^^^ B) ||| (C ^^^ E)) ≠ 0#32 := fun e => h (by
      rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff] at e; exact e)
    have h1 : (1 : BitVec 32) ≤ ((A ^^^ B) ||| (C ^^^ E)) := by
      rw [BitVec.le_def]
      have : ((A ^^^ B) ||| (C ^^^ E)).toNat ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      show 1 ≤ _; omega_using [this]
    have hs : (((A ^^^ B) ||| (C ^^^ E)) - 1) >>> 31 = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le h1, Nat.shiftRight_eq_div_pow]
      show _ = 0
      exact Nat.div_eq_of_lt (by have : (1 : BitVec 32).toNat = 1 := rfl; omega_using [hx, this])
    rw [hs]; decide

/-! ## The multiplication by `n` -/

/-- `mulN n r`: `r ← r·n`, writing only `r` and the flags. -/
theorem mulN_ok {n : Nat} {r : Reg} {x : Nat} (hx : s.gpr r = BitVec.ofNat 32 x)
    (k : ∀ s', Upd s s' r (BitVec.ofNat 32 (x * n)) → WP isa (.block is) s' Q) :
    WP isa (.block (mulN n r ++ is)) s Q := by
  simp only [mulN, List.cons_append, List.nil_append]
  refine wp_imul3 fun s' u => k s' ?_
  rw [hx, ← BitVec.ofNat_mul] at u
  exact u

end VG.Proof.SlhDsa.X86.Wots4

/-! ## What holds everywhere

The facts of the entry state the proof uses (`Entry`), what holds at every
point of the leaf's body (`Base`: the permissions, `esp`, `ebx`, and the
frame of what the function may change, `wch`, from the state after the
leaf's push), the ranges of `scratch` and of the signature as the code's
32-bit pointers compute them, what the function never changes (`Out`), and
the blocks that write a field of a lane or read an argument, with `Base`.
-/

namespace VG.Proof.SlhDsa.X86.Wots4

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86
open VG.Proof.MlKem.X86 (P0 E0 frameR P0_esp P0_wr)

/-! ## The layout, as numbers -/

theorem laneA_eq (k : Nat) : Layout.laneA k = 3296 + 128 * k := rfl
theorem laneB_eq (k : Nat) : Layout.laneB k = 3808 + 2208 * k := rfl
theorem oN_eq : Layout.oN = 12640 := rfl
theorem oVars_eq : Layout.oVars = 2400 := rfl
theorem oDigits_eq : Layout.oDigits = 30368 := rfl
theorem oSkSeed_eq : Layout.oSkSeed = 3168 := rfl
theorem oKeccak_eq : Layout.oKeccak = 31648 := rfl
theorem oSigTmp_eq : Layout.oSigTmp = 32160 := rfl
theorem nodeSlots_eq : Layout.nodeSlots = 520 := rfl
theorem strideA_eq : Layout.strideA = 128 := rfl
theorem strideB_eq : Layout.strideB = 2208 := rfl
theorem oA_eq : Layout.oA = 3296 := rfl
theorem oB_eq : Layout.oB = 3808 := rfl

/-! ## Sizes of the parameter sets -/

/-- The parameter sets this code serves: `n` 16 or 32, `lg_w = 4`, and a
family whose `thash4` computes their tweakable hashes. -/
structure Sz (p : Params) : Prop where
  nv : p.n = 16 ∨ p.n = 32
  len : p.len = 2 * p.n + 3
  lgw : p.lgw = 4
  fam : FamOk p

theorem Sz.n16 {p : Params} (h : Sz p) : 16 ≤ p.n := by rcases h.nv with e | e <;> rw [e] <;> decide
theorem Sz.n32 {p : Params} (h : Sz p) : p.n ≤ 32 := by rcases h.nv with e | e <;> rw [e] <;> decide
theorem Sz.n4 {p : Params} (h : Sz p) : 4 * (p.n / 4) = p.n := by rcases h.nv with e | e <;> rw [e]
theorem Sz.n8 {p : Params} (h : Sz p) : p.n % 8 = 0 := by rcases h.nv with e | e <;> rw [e] <;> decide
theorem Sz.len67 {p : Params} (h : Sz p) : p.len ≤ 67 := by have := h.len; have := h.n32; omega_using [h.len, this]
theorem Sz.lenN {p : Params} (h : Sz p) : p.len * p.n ≤ 2144 := by
  rcases h.nv with e | e <;> (rw [h.len, e]; try decide)

/-- `i·n + n ≤ len·n` for a chain `i`. -/
theorem chain_le {p : Params} {i : Nat} (hi : i < p.len) : i * p.n + p.n ≤ p.len * p.n := by
  have := Nat.mul_le_mul_right p.n (show i + 1 ≤ p.len by omega_using [hi]); rwa [Nat.add_mul, Nat.one_mul] at this

/-! ## The entry state -/

variable (p : Params)

/-- The layout of `p`. -/
abbrev L : Layout := ⟨p.n, p.len⟩

/-- What the proof uses of the entry state `σ`: `scratch` (`S`), the
arguments, the regions, and the values of the working space; `thash4`'s
calls take at most `stk4` bytes below the stack pointer, the function's
`stk4 + 36`. -/
structure Entry (stk4 : Nat) (σ : State) (S sig : Addr) (kp idx : Nat) (pkSeed a16 skSeed : List Byte) : Prop where
  S_eq : (σ.gpr .ebx).setWidth 64 = S
  kp_eq : (arg σ 0).toNat = kp
  sig_eq : (arg σ 1).setWidth 64 = sig
  idx_eq : (arg σ 2).toNat = idx
  reg : Regions 3 (stk4 + 36) σ [] ⟨sig, p.len * p.n⟩
  env : Env p σ.mem S pkSeed a16
  sk : SkAt p σ.mem S skSeed
  kp4 : kp % 4 = 0
  kpN : (kp + 4) * p.n ≤ 32 * Layout.nodeSlots
  idx30 : idx ≤ 2 ^ 30
  dig : ∀ i < p.len, digitAt σ.mem S i < 16

/-- What `wotsLeaves4` may change from the state after its push: what the
contract allows in `scratch`, the signature, and the stack below the leaf's
frame that the calls of `thash4` use. -/
def wch (stk4 : Nat) (σ : State) (S sig : Addr) (kp : Nat) : List Region :=
  wotsChanges p S kp ++ [⟨sig, p.len * p.n⟩, below (σ.gpr .esp - 16) (20 + stk4)]

/-- What holds at every point of the leaf's body, from the entry state `σ`. -/
structure Base (stk4 : Nat) (σ : State) (S sig : Addr) (kp : Nat) (t : State) : Prop where
  rd : t.rd = σ.rd
  wr : t.wr = below (σ.gpr .esp) 16 :: σ.wr
  esp : t.gpr .esp = σ.gpr .esp - 16
  ebx : t.gpr .ebx = σ.gpr .ebx
  frame : Frame (wch p stk4 σ S sig kp) (P0 σ).mem t.mem

variable {p} {stk4 : Nat} {σ : State} {S sig : Addr} {kp idx : Nat} {pkSeed a16 skSeed : List Byte}

theorem base_P0 : Base p stk4 σ S sig kp (P0 σ) :=
  ⟨pushed_rd _ _, P0_wr σ, P0_esp σ, pushed_gpr _ _ (by decide), Frame.refl _ _⟩

namespace Entry

variable (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed)
include hE

theorem fit32 : (σ.gpr .ebx).toNat + 65536 ≤ 2 ^ 32 := by have := hE.reg.scr_fit; simpa [scratchLen] using this

theorem scr_fit : S.toNat + 65536 ≤ 2 ^ 64 := by
  rw [← hE.S_eq, Proof.MlKem.X86.toNat_setWidth64]; have := hE.fit32; omega_using [this]

theorem sig_fit : sig.toNat + p.len * p.n ≤ 2 ^ 32 := by
  have := hE.reg.out_fit; simpa using this

theorem sig32 : (arg σ 1).toNat + p.len * p.n ≤ 2 ^ 32 := by
  have := hE.sig_fit; rw [← hE.sig_eq, Proof.MlKem.X86.toNat_setWidth64] at this; exact this

theorem esp36 : stk4 + 36 ≤ (σ.gpr .esp).toNat := hE.reg.sp

theorem esp16 : (σ.gpr .esp).toNat + 16 ≤ 2 ^ 32 := by have := hE.reg.sp'; omega_using [this]

/-- An address in `scratch`, as an instruction computes it from `ebx`. -/
theorem addr_S {o : Nat} (ho : o < 65536) : addr (σ.gpr .ebx) o = at' S o := by
  rw [addr_eq (by have := hE.fit32; omega_using [this, ho]), hE.S_eq]

/-- An address in `scratch`, from `ebx + a`. -/
theorem addr_Sk {a o : Nat} (ho : a + o < 65536) :
    addr (σ.gpr .ebx + BitVec.ofNat 32 a) o = at' S (a + o) := by
  rw [Proof.MlKem.X86.addr_add (by have := hE.fit32; omega_using [this, ho]), hE.S_eq]

/-- An address in the signature, from `sig + a`. -/
theorem addr_sig {a o : Nat} (ho : a + o < p.len * p.n) :
    addr (arg σ 1 + BitVec.ofNat 32 a) o = sig + BitVec.ofNat 64 (a + o) := by
  rw [Proof.MlKem.X86.addr_add (by have := hE.sig32; omega_using [this, ho]), hE.sig_eq]

/-- A range of `scratch` is writable. -/
theorem inScr {t : State} (hw : t.wr = below (σ.gpr .esp) 16 :: σ.wr) {o n : Nat} (h : o + n ≤ 65536) :
    InRegions t.wr (at' S o) n :=
  ⟨⟨S, 65536⟩, by rw [hw, hE.reg.wr_eq, ← hE.S_eq]; simp [scratchLen], Offset.contains_base S h (by
    have := hE.scr_fit; omega_using [this, h])⟩

theorem inScr' {t : State} (hw : t.wr = below (σ.gpr .esp) 16 :: σ.wr) {o n : Nat} (h : o + n ≤ 65536) :
    InRegions (t.rd ++ t.wr) (at' S o) n := by
  obtain ⟨r, hr', hc⟩ := hE.inScr hw h
  exact ⟨r, List.mem_append_right _ hr', hc⟩

/-- A range of the signature is writable. -/
theorem inSig {t : State} (hw : t.wr = below (σ.gpr .esp) 16 :: σ.wr) {o n : Nat} (h : o + n ≤ p.len * p.n)
    (hn : 0 < n) : InRegions t.wr (sig + BitVec.ofNat 64 o) n :=
  ⟨⟨sig, p.len * p.n⟩, by rw [hw, hE.reg.wr_eq]; simp, Offset.contains_base sig h (by
    have := hE.sig_fit; omega_using [this, h, hn])⟩

theorem inSig' {t : State} (hw : t.wr = below (σ.gpr .esp) 16 :: σ.wr) {o n : Nat} (h : o + n ≤ p.len * p.n)
    (hn : 0 < n) : InRegions (t.rd ++ t.wr) (sig + BitVec.ofNat 64 o) n := by
  obtain ⟨r, hr', hc⟩ := hE.inSig hw h hn
  exact ⟨r, List.mem_append_right _ hr', hc⟩

omit hE in
/-- Two ranges of `scratch`. -/
theorem dscr {a n b m : Nat} (h : a + n ≤ b ∨ b + m ≤ a) (ha : a + n ≤ 65536) (hb : b + m ≤ 65536) :
    Region.Disjoint ⟨at' S a, n⟩ ⟨at' S b, m⟩ :=
  Offset.disjoint S h (by omega_using [ha]) (by omega_using [hb])

/-- A range of the signature and one of `scratch` below `oSigTmp`. -/
theorem dsig {o l a m : Nat} (hl : o + l ≤ p.len * p.n) (ha : a + m ≤ Layout.oSigTmp) :
    Region.Disjoint ⟨sig + BitVec.ofNat 64 o, l⟩ ⟨at' S a, m⟩ := by
  have h := hE.reg.out_scr
  rw [show scrA σ = S from hE.S_eq] at h
  exact (h.sub_left (Offset.sub_base sig hl)).sub_right (Offset.sub_base S ha)

/-- The stack below `esp` on entry and a range of `scratch`. -/
theorem dstk0 {a m : Nat} (ha : a + m ≤ 65536) :
    Region.Disjoint (below (σ.gpr .esp) (stk4 + 36)) ⟨at' S a, m⟩ := by
  have h := hE.reg.stk_scr
  simp only [scrR, scrA, hE.S_eq] at h
  exact h.sub_right (Offset.sub_base S (by simp only [scratchLen]; omega_using [ha]))

/-- The calls' stack is within the stack below `esp` on entry. -/
theorem stk_sub : Region.Sub (below (σ.gpr .esp - 16) (20 + stk4)) (below (σ.gpr .esp) (stk4 + 36)) :=
  below_inner (by omega_using []) hE.esp36

/-- The leaf's frame is within the stack below `esp` on entry. -/
theorem frame_sub : Region.Sub (below (σ.gpr .esp) 16) (below (σ.gpr .esp) (stk4 + 36)) :=
  below_sub (by omega_using []) hE.esp36

/-- The calls' stack and a range of `scratch`. -/
theorem dstk {a m : Nat} (ha : a + m ≤ 65536) :
    Region.Disjoint (below (σ.gpr .esp - 16) (20 + stk4)) ⟨at' S a, m⟩ :=
  (hE.dstk0 ha).sub_left hE.stk_sub

/-- The calls' stack and the signature. -/
theorem dstk_sig : Region.Disjoint (below (σ.gpr .esp - 16) (20 + stk4)) ⟨sig, p.len * p.n⟩ :=
  hE.reg.stk_out.sub_left hE.stk_sub

/-- The signature and `scratch` before its copy. -/
theorem sig_scr {a m : Nat} (ha : a + m ≤ Layout.oSigTmp) : Region.Disjoint ⟨sig, p.len * p.n⟩ ⟨at' S a, m⟩ := by
  have h := hE.reg.out_scr
  rw [show scrA σ = S from hE.S_eq] at h
  exact h.sub_right (Offset.sub_base S ha)

/-- The stack below the leaf's frame and the leaf's frame. -/
theorem stk_frame : Region.Disjoint (below (σ.gpr .esp - 16) (20 + stk4)) (below (σ.gpr .esp) 16) := by
  have h := hE.esp36
  have h16 : 20 + stk4 ≤ (σ.gpr .esp - 16).toNat := by
    rw [show σ.gpr .esp - 16 = σ.gpr .esp - BitVec.ofNat 32 16 from rfl, sub_toNat (by omega_using [h])]
    omega_using [h]
  have e : below (σ.gpr .esp - 16) (20 + stk4) =
      ⟨(σ.gpr .esp - 16).setWidth 64 - BitVec.ofNat 64 (20 + stk4), 20 + stk4⟩ := by
    simp only [below]; rw [Taint.sub_setWidth h16]
  have e2 : below (σ.gpr .esp) 16 = ⟨(σ.gpr .esp - 16).setWidth 64, 16⟩ := rfl
  rw [e, e2]
  exact Offset.below_disjoint _ (by have := (σ.gpr .esp).isLt; omega_using [h, this])

end Entry

/-! ## The regions of `wch` -/

/-- A range of lane tails and the rest of `wotsChanges` lie in `scratch`
below its copy of the signature. -/
theorem wotsChanges_sub (hz : Sz p) (hkp : (kp + 4) * p.n ≤ 32 * Layout.nodeSlots) :
    ∀ r ∈ wotsChanges p S kp, Region.Sub r ⟨S, Layout.oSigTmp⟩ := by
  have hn := hz.n32
  have hkp' : kp * p.n + 4 * p.n ≤ 16640 := by rw [nodeSlots_eq, Nat.add_mul] at hkp; exact hkp
  intro r hr
  simp only [wotsChanges, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at hr
  rcases hr with ((rfl | rfl | rfl) | ⟨k, hk, rfl | rfl⟩) | rfl | rfl
  · exact Region.sub_prefix (by decide)
  · exact Offset.sub_base S (by decide)
  · exact Offset.sub_base S (by decide)
  · exact Offset.sub_base S (by rw [laneA_eq, strideA_eq, oSigTmp_eq]; omega_using [hk, hn])
  · exact Offset.sub_base S (by rw [laneB_eq, strideB_eq, oSigTmp_eq]; omega_using [hk, hn])
  · exact Offset.sub_base S (by rw [oN_eq, oSigTmp_eq]; omega_using [hkp'])
  · exact Offset.sub_base S (by decide)

/-- A range of `scratch` outside what `wch` allows to change: the table of
`thash4`, the keys, the lanes' `PK.seed` and `a16`, the roots to the FORS
indices. -/
def Out (p : Params) (a l : Nat) : Prop :=
  (1600 ≤ a ∧ a + l ≤ 2368) ∨ (2528 ≤ a ∧ a + l ≤ 3296) ∨
    (3296 ≤ a ∧ a + l ≤ 3808 ∧ (a - 3296) % 128 + l ≤ p.n + 16) ∨
    (3808 ≤ a ∧ a + l ≤ 12640 ∧ (a - 3808) % 2208 + l ≤ p.n + 16) ∨ (29280 ≤ a ∧ a + l ≤ 31648)

theorem Out.hi {a l : Nat} (h : Out p a l) : a + l ≤ 31648 := by unfold Out at h; omega_using [h]

theorem Out.disj (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {a l : Nat} (h : Out p a l) :
    ∀ R ∈ wch p stk4 σ S sig kp, Region.Disjoint ⟨at' S a, l⟩ R := by
  have hn := hz.n32
  have hkp : kp * p.n + 4 * p.n ≤ 16640 := by have := hE.kpN; rw [nodeSlots_eq, Nat.add_mul] at this; exact this
  have ha : a + l ≤ 31648 := h.hi
  intro R hR
  simp only [wch, wotsChanges, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at hR
  rcases hR with (((rfl | rfl | rfl) | ⟨k, hk, rfl | rfl⟩) | rfl | rfl) | rfl | rfl
  · exact Offset.disjoint_base S (by unfold Out at h; omega_using [h]) (by omega_using [ha])
  · exact Entry.dscr (by unfold Out at h; omega_using [h]) (by omega_using [ha]) (by decide)
  · exact Entry.dscr (by unfold Out at h; rw [oVars_eq]; omega_using [h]) (by omega_using [ha]) (by decide)
  · exact Entry.dscr (by unfold Out at h; rw [laneA_eq, strideA_eq]; omega_using [h, hk, hn]) (by omega_using [ha])
      (by rw [laneA_eq, strideA_eq]; omega_using [hk, hn])
  · exact Entry.dscr (by unfold Out at h; rw [laneB_eq, strideB_eq]; omega_using [h, hk, hn]) (by omega_using [ha])
      (by rw [laneB_eq, strideB_eq]; omega_using [hk, hn])
  · exact Entry.dscr (by unfold Out at h; rw [oN_eq]; omega_using [h, hkp]) (by omega_using [ha])
      (by rw [oN_eq]; omega_using [hkp])
  · exact Entry.dscr (Or.inl (by rw [oKeccak_eq]; omega_using [ha])) (by omega_using [ha]) (by decide)
  · exact (hE.sig_scr (by rw [oSigTmp_eq]; omega_using [ha])).symm
  · exact (hE.dstk (by omega_using [ha])).symm

/-- The push leaves `scratch`. -/
theorem P0_scr (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) {a l : Nat} (ha : a + l ≤ 65536) :
    bytesAt (P0 σ).mem (at' S a) l = bytesAt σ.mem (at' S a) l :=
  Proof.MlKem.bytesAt_frame (pushed_frame (rs := Impl.MlKem.X86.saveRegs) (by decide) (by
      have := hE.esp36; show 16 ≤ _; omega_using [this]))
    (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ((hE.dstk0 ha).sub_left hE.frame_sub).symm) (by omega_using [ha])

theorem Base.bytes {t : State} (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p)
    (hb : Base p stk4 σ S sig kp t) {a l : Nat} (h : Out p a l) : bytesAt t.mem (at' S a) l = bytesAt σ.mem (at' S a) l := by
  rw [Proof.MlKem.bytesAt_frame hb.frame (h.disj hE hz) (by have := h.hi; omega_using [this]),
    P0_scr hE (by have := h.hi; omega_using [this])]

theorem Base.env {t : State} (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p)
    (hb : Base p stk4 σ S sig kp t) : Env p t.mem S pkSeed a16 := by
  have hn := hz.n32
  refine ⟨?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · refine (famOf p).tab_congr hE.env.rc fun q h₁ h₂ => ?_
    have := hb.bytes hE hz (a := q) (l := 1) (Or.inl ⟨h₁, by omega_using [h₂]⟩)
    simpa [bytesAt] using this
  · rw [hb.bytes hE hz (by unfold Out; rw [laneA_eq]; right; right; left; omega_using [hk, hn])]; exact hE.env.seedA k hk
  · rw [hb.bytes hE hz (by unfold Out; rw [laneB_eq]; right; right; right; left; omega_using [hk, hn])]
    exact hE.env.seedB k hk
  · rw [hb.bytes hE hz (by unfold Out; rw [laneA_eq]; right; right; left; omega_using [hk, hn])]; exact hE.env.adrsA k hk
  · rw [hb.bytes hE hz (by unfold Out; rw [laneB_eq]; right; right; right; left; omega_using [hk, hn])]
    exact hE.env.adrsB k hk

theorem Base.sk {t : State} (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p)
    (hb : Base p stk4 σ S sig kp t) : SkAt p t.mem S skSeed := by
  have hn := hz.n32
  unfold SkAt; rw [hb.bytes hE hz (by unfold Out; rw [oSkSeed_eq]; right; left; omega_using [hn])]; exact hE.sk

theorem Base.digit {t : State} (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p)
    (hb : Base p stk4 σ S sig kp t) {i : Nat} (hi : i < p.len) :
    t.mem (at' S (Layout.oDigits + i)) = σ.mem (at' S (Layout.oDigits + i)) := by
  have hl := hz.len67
  have := hb.bytes hE hz (a := Layout.oDigits + i) (l := 1)
    (by unfold Out; rw [oDigits_eq]; right; right; right; right; omega_using [hi, hl])
  simpa [bytesAt] using this

/-! ## The arguments -/

/-- Argument `i`, as the body addresses it. -/
theorem arg_addr (σ : State) (i : Nat) : addr (σ.gpr .esp - 16) (20 + 4 * i) = argAddr σ i := by
  have := Proof.MlKem.X86.P0_argAddr σ i; rw [P0_esp] at this; exact this

/-- The arguments are apart from what `wch` lets change. -/
theorem args_wch (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) :
    ∀ r ∈ wch p stk4 σ S sig kp, Region.Disjoint (argsR σ 3) r := by
  intro r hr
  simp only [wch, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | rfl | rfl
  · have h := hE.reg.args_scr
    simp only [scrR, scrA, hE.S_eq] at h
    exact h.sub_right fun x hx => Region.sub_prefix (by simp only [scratchLen]; decide)
      x (wotsChanges_sub hz hE.kpN r hr x hx)
  · exact hE.reg.args_out
  · exact (hE.reg.stk_args.sub_left hE.stk_sub).symm

theorem Base.arg {t : State} (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p)
    (hb : Base p stk4 σ S sig kp t) {i : Nat} (hi : i < 3) : t.mem.readW (argAddr σ i) 32 = arg σ i := by
  have h16 : 16 ≤ (E0 σ).toNat := by have := hE.esp36; show 16 ≤ (σ.gpr .esp).toNat; omega_using [this]
  have hfit : (E0 σ).toNat + 4 + 4 * 3 ≤ 2 ^ 32 := hE.reg.sp'
  rw [hb.frame.readW (Proof.MlKem.X86.arg_contains hi hfit) (args_wch hE hz) (by decide)]
  refine Proof.MlKem.X86.P0_arg h16 hi hfit ?_
  have e : (⟨(E0 σ).setWidth 64 - 16#64, 16⟩ : Region) = below (σ.gpr .esp) 16 := by
    simp only [below]; rw [Taint.sub_setWidth h16]
  rw [e]
  exact (hE.reg.stk_args.sub_left hE.frame_sub)

theorem Base.argIn {t : State} (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed)
    (hb : Base p stk4 σ S sig kp t) {i : Nat} (hi : i < 3) : InRegions (t.rd ++ t.wr) (argAddr σ i) 4 := by
  rw [hb.rd]
  refine ⟨argsR σ 3, List.mem_append_left _ (by rw [hE.reg.rd_eq]; exact List.mem_cons_self ..), ?_⟩
  exact Proof.MlKem.X86.arg_contains hi (by have := hE.reg.sp'; exact this)

/-- `kp`, as a 32-bit value. -/
theorem Entry.arg0 (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) : arg σ 0 = BitVec.ofNat 32 kp := by
  rw [← hE.kp_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem Entry.arg2 (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) : arg σ 2 = BitVec.ofNat 32 idx := by
  rw [← hE.idx_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem Entry.kp_lt (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) : kp + 4 ≤ 1040 := by
  have h2 : (kp + 4) * 16 ≤ (kp + 4) * p.n := Nat.mul_le_mul_left _ hz.n16
  have h3 := hE.kpN
  rw [nodeSlots_eq] at h3
  omega_using [h2, h3]

/-! ## `Base` through writes -/

theorem Base.regs {t t' : State} (hb : Base p stk4 σ S sig kp t) (hm : t'.mem = t.mem) (hrd : t'.rd = t.rd)
    (hwr : t'.wr = t.wr) (hsp : t'.gpr .esp = t.gpr .esp) (hbx : t'.gpr .ebx = t.gpr .ebx) :
    Base p stk4 σ S sig kp t' :=
  ⟨by rw [hrd, hb.rd], by rw [hwr, hb.wr], by rw [hsp, hb.esp], by rw [hbx, hb.ebx], by rw [hm]; exact hb.frame⟩

/-- `Base` through a change of memory within regions of `wch`. -/
theorem Base.ofFrame {t t' : State} (hb : Base p stk4 σ S sig kp t) (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr)
    (hsp : t'.gpr .esp = t.gpr .esp) (hbx : t'.gpr .ebx = t.gpr .ebx) {rs : List Region}
    (hf : Frame rs t.mem t'.mem) (hs : ∀ r ∈ rs, ∃ R ∈ wch p stk4 σ S sig kp, Region.Sub r R) :
    Base p stk4 σ S sig kp t' :=
  ⟨by rw [hrd, hb.rd], by rw [hwr, hb.wr], by rw [hsp, hb.esp], by rw [hbx, hb.ebx], hb.frame.trans (hf.sub hs)⟩

theorem frame_cat {rs rs' : List Region} {m₁ m₂ m₃ : Mem} (h₁ : Frame rs m₁ m₂) (h₂ : Frame rs' m₂ m₃) :
    Frame (rs ++ rs') m₁ m₃ :=
  (h₁.mono fun _ hr => List.mem_append_left _ hr).trans (h₂.mono fun _ hr => List.mem_append_right _ hr)

/-- The lane tails are in `wch`. -/
theorem tailA_mem (k : Nat) (hk : k < 4) (stk4 : Nat) (σ : State) (S sig : Addr) (kp : Nat) :
    (⟨at' S (Layout.laneA k + p.n + 16), Layout.strideA - p.n - 16⟩ : Region) ∈ wch p stk4 σ S sig kp := by
  simp only [wch, wotsChanges, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inl (Or.inl (Or.inr ⟨k, hk, List.mem_cons_self ..⟩))

theorem tailB_mem (k : Nat) (hk : k < 4) (stk4 : Nat) (σ : State) (S sig : Addr) (kp : Nat) :
    (⟨at' S (Layout.laneB k + p.n + 16), Layout.strideB - p.n - 16⟩ : Region) ∈ wch p stk4 σ S sig kp := by
  simp only [wch, wotsChanges, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inl (Or.inl (Or.inr ⟨k, hk, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩))

theorem sub_tailA {S : Addr} {k a l : Nat} (h₁ : p.n + 16 ≤ a) (h₂ : a + l ≤ Layout.strideA) :
    Region.Sub ⟨at' S (Layout.laneA k + a), l⟩ ⟨at' S (Layout.laneA k + p.n + 16), Layout.strideA - p.n - 16⟩ := by
  have e : at' S (Layout.laneA k + a) = at' S (Layout.laneA k + p.n + 16) + BitVec.ofNat 64 (a - (p.n + 16)) := by
    rw [Offset.add_add, show Layout.laneA k + p.n + 16 + (a - (p.n + 16)) = Layout.laneA k + a by omega_using [h₁]]
  rw [e]; exact Offset.sub_base _ (by omega_using [h₁, h₂])

theorem sub_tailB {S : Addr} {k a l : Nat} (h₁ : p.n + 16 ≤ a) (h₂ : a + l ≤ Layout.strideB) :
    Region.Sub ⟨at' S (Layout.laneB k + a), l⟩ ⟨at' S (Layout.laneB k + p.n + 16), Layout.strideB - p.n - 16⟩ := by
  have e : at' S (Layout.laneB k + a) = at' S (Layout.laneB k + p.n + 16) + BitVec.ofNat 64 (a - (p.n + 16)) := by
    rw [Offset.add_add, show Layout.laneB k + p.n + 16 + (a - (p.n + 16)) = Layout.laneB k + a by omega_using [h₁]]
  rw [e]; exact Offset.sub_base _ (by omega_using [h₁, h₂])

/-- A 4-byte range of a lane tail of `A` or `B`. -/
def InTail (p : Params) (a : Nat) : Prop :=
  ∃ k < 4, (Layout.laneA k + p.n + 16 ≤ a ∧ a + 4 ≤ Layout.laneA k + Layout.strideA) ∨
    (Layout.laneB k + p.n + 16 ≤ a ∧ a + 4 ≤ Layout.laneB k + Layout.strideB)

theorem InTail.sub {a : Nat} (h : InTail p a) (stk4 : Nat) (σ : State) (S sig : Addr) (kp : Nat) :
    ∃ R ∈ wch p stk4 σ S sig kp, Region.Sub ⟨at' S a, 4⟩ R := by
  obtain ⟨k, hk, hA | hB⟩ := h
  · refine ⟨_, tailA_mem k hk stk4 σ S sig kp, ?_⟩
    have e := sub_tailA (p := p) (S := S) (k := k) (a := a - Layout.laneA k) (l := 4) (by omega_using [hA])
      (by omega_using [hA])
    rwa [Nat.add_sub_cancel' (by omega_using [hA])] at e
  · refine ⟨_, tailB_mem k hk stk4 σ S sig kp, ?_⟩
    have e := sub_tailB (p := p) (S := S) (k := k) (a := a - Layout.laneB k) (l := 4) (by omega_using [hB])
      (by omega_using [hB])
    rwa [Nat.add_sub_cancel' (by omega_using [hB])] at e

theorem InTail.hi {a : Nat} (h : InTail p a) : a + 4 ≤ 12640 := by
  obtain ⟨k, hk, hA | hB⟩ := h
  · rw [laneA_eq, strideA_eq] at hA; omega_using [hA, hk]
  · rw [laneB_eq, strideB_eq] at hB; omega_using [hB, hk]

variable {is : List Instr} {Q : State → Prop}

/-- `setFieldR` in a lane tail, with `Base`. -/
theorem setFieldR_base (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) {t : State}
    (hb : Base p stk4 σ S sig kp t) {a : Nat} {r : Reg} (ha : InTail p a)
    (k : ∀ t', Base p stk4 σ S sig kp t' → (∀ g, g ≠ .eax → t'.gpr g = t.gpr g) →
      bytesAt t'.mem (at' S a) 4 = toByte (t.gpr r).toNat 4 → Frame [⟨at' S a, 4⟩] t.mem t'.mem →
      WP isa (.block is) t' Q) :
    WP isa (.block (setFieldR .ebx a r ++ is)) t Q := by
  have hS := hE.addr_S (o := a) (by have := ha.hi; omega_using [this])
  refine setFieldR_ok (by decide) hb.ebx (by rw [hS]; exact hE.inScr hb.wr (by have := ha.hi; omega_using [this]))
    fun t' f => ?_
  rw [hS] at f
  obtain ⟨R, hR, hs⟩ := ha.sub stk4 σ S sig kp
  exact k t' (hb.ofFrame f.rd f.wr (f.gpr _ (by decide)) (f.gpr _ (by decide)) f.frame fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact ⟨R, hR, hs⟩) f.gpr f.bytes f.frame

/-- `setField` in a lane tail, with `Base`. -/
theorem setField_base (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) {t : State}
    (hb : Base p stk4 σ S sig kp t) {a v : Nat} (ha : InTail p a) (hv : v < 2 ^ 32)
    (k : ∀ t', Base p stk4 σ S sig kp t' → (∀ g, g ≠ .eax → t'.gpr g = t.gpr g) →
      bytesAt t'.mem (at' S a) 4 = toByte v 4 → Frame [⟨at' S a, 4⟩] t.mem t'.mem →
      WP isa (.block is) t' Q) :
    WP isa (.block (setField .ebx a v ++ is)) t Q := by
  have hS := hE.addr_S (o := a) (by have := ha.hi; omega_using [this])
  refine setField_ok (by decide) hb.ebx hv (by rw [hS]; exact hE.inScr hb.wr (by have := ha.hi; omega_using [this]))
    fun t' f => ?_
  rw [hS] at f
  obtain ⟨R, hR, hs⟩ := ha.sub stk4 σ S sig kp
  exact k t' (hb.ofFrame f.rd f.wr (f.gpr _ (by decide)) (f.gpr _ (by decide)) f.frame fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact ⟨R, hR, hs⟩) f.gpr f.bytes f.frame

/-- Four bytes of `scratch` that writes of four bytes elsewhere leave. -/
theorem keep4 {m m' : Mem} {S : Addr} {as : List Nat} (hf : Frame (as.map fun a => ⟨at' S a, 4⟩) m m') {b : Nat}
    (h : ∀ a ∈ as, (a + 4 ≤ b ∨ b + 4 ≤ a) ∧ a + 4 ≤ 65536) (hb : b + 4 ≤ 65536) :
    bytesAt m' (at' S b) 4 = bytesAt m (at' S b) 4 :=
  Proof.MlKem.bytesAt_frame hf (fun r hr => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact Entry.dscr (Or.symm (h a ha).1) hb (h a ha).2) (by decide)

/-- A range of `scratch` that a write of `l` bytes elsewhere in it leaves. -/
theorem keepScr {m m' : Mem} {S : Addr} {a l b k : Nat} (hf : Frame [⟨at' S a, l⟩] m m')
    (h : a + l ≤ b ∨ b + k ≤ a) (ha : a + l ≤ 65536) (hb : b + k ≤ 65536) :
    bytesAt m' (at' S b) k = bytesAt m (at' S b) k :=
  Proof.MlKem.bytesAt_frame hf (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact Entry.dscr (Or.symm h) hb ha) (by omega_using [hb])

end VG.Proof.SlhDsa.X86.Wots4

/-! ## The setup and the blocks of a chain

The setup of the lanes' addresses (`setup_ok`), what the lanes of `A` hold
(`LaneA`: an address of the type `ty`, key pair `κ`, chain `c`, hash `h`, and
a message, so that `thash4` computes `F`, or `PRF`: `laneA_msg`), and the
blocks of a chain: the private key values' addresses and messages
(`prfs_ok`), the type `WOTS_HASH` (`hashType`), the masked capture of the
signature (`capture_ok`), the hash addresses (`hashAdrs`), and the chain
ends to the lanes of `B` (`toB_ok`).
-/

namespace VG.Proof.SlhDsa.X86.Wots4

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86
open VG.Proof.MlKem.X86 (P0 E0 frameR P0_esp P0_wr)
open VG.Proof.SlhDsa (fld)

variable {p : Params} {stk4 : Nat} {σ : State} {S sig : Addr} {kp idx : Nat} {pkSeed a16 skSeed : List Byte}

/-! ## Blocks over the four lanes -/

theorem wp_range_flatMap {f : Nat → List Instr} {P : Nat → State → Prop} :
    ∀ (K : Nat) {s : State}, P 0 s → (∀ j < K, ∀ t, P j t → WP isa (.block (f j)) t (P (j + 1))) →
      WP isa (.block ((List.range K).flatMap f)) s (P K)
  | 0, _, h0, _ => WP.block_nil h0
  | K + 1, _, h0, hs => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact WP.block_append (WP.mono (wp_range_flatMap K h0 fun j hj => hs j (by omega_using [hj]))
      fun t ht => hs K (by omega_using []) t ht)

theorem bytesAt_ext {m m' : Mem} {a a' : Addr} {n : Nat}
    (h : ∀ i < n, m' (a' + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i)) : bytesAt m' a' n = bytesAt m a n := by
  simp only [bytesAt]
  exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

/-! ## Reading the arguments -/

theorem arg_addr0 (σ : State) : addr (σ.gpr .esp - 16) 20 = argAddr σ 0 := arg_addr σ 0
theorem arg_addr1 (σ : State) : addr (σ.gpr .esp - 16) 24 = argAddr σ 1 := arg_addr σ 1
theorem arg_addr2 (σ : State) : addr (σ.gpr .esp - 16) 28 = argAddr σ 2 := arg_addr σ 2

/-! ## The setup -/

/-- Field `off` (16, 20, 24 or 28 bytes after `PK.seed`) of the address of
lane `k` of `A`, and of `B`. -/
abbrev fA (p : Params) (m : Mem) (S : Addr) (k off : Nat) : List Byte := bytesAt m (at' S (Layout.laneA k + p.n + off)) 4
abbrev fB (p : Params) (m : Mem) (S : Addr) (k off : Nat) : List Byte := bytesAt m (at' S (Layout.laneB k + p.n + off)) 4

/-- Lane `k`'s fields after the setup. -/
structure LaneSet (p : Params) (m : Mem) (S : Addr) (kp k : Nat) : Prop where
  a20 : fA p m S k 20 = toByte (kp + k) 4
  b16 : fB p m S k 16 = toByte 1 4
  b20 : fB p m S k 20 = toByte (kp + k) 4
  b24 : fB p m S k 24 = toByte 0 4
  b28 : fB p m S k 28 = toByte 0 4

/-- The fields of lane `k` that the setup writes. -/
def setupOffs (p : Params) (k : Nat) : List Nat :=
  [Layout.laneA k + p.n + 20, Layout.laneB k + p.n + 20, Layout.laneB k + p.n + 16, Layout.laneB k + p.n + 24,
    Layout.laneB k + p.n + 28]

theorem setupOffs_tail (hz : Sz p) {k : Nat} (hk : k < 4) : ∀ a ∈ setupOffs p k, InTail p a := by
  have := hz.n32
  intro a ha
  simp only [setupOffs, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact ⟨k, hk, Or.inl (by rw [strideA_eq]; omega_using [this])⟩
  all_goals exact ⟨k, hk, Or.inr (by rw [strideB_eq]; omega_using [this])⟩

theorem setupOffs_far (hz : Sz p) {k k' : Nat} (hk : k < 4) (hk' : k' < k) :
    ∀ a ∈ setupOffs p k, ∀ off, 16 ≤ off → off ≤ 28 →
      ((a + 4 ≤ Layout.laneA k' + p.n + off ∨ Layout.laneA k' + p.n + off + 4 ≤ a) ∧ a + 4 ≤ 65536) ∧
      ((a + 4 ≤ Layout.laneB k' + p.n + off ∨ Layout.laneB k' + p.n + off + 4 ≤ a) ∧ a + 4 ≤ 65536) := by
  have := hz.n32
  intro a ha off h₁ h₂
  simp only [setupOffs, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp only [laneA_eq, laneB_eq] <;> omega_using [this, hk, hk', h₁, h₂]

theorem LaneSet.keep {m m' : Mem} {k k' : Nat} (hz : Sz p) (hk : k < 4) (hk' : k' < k)
    (hl : LaneSet p m S kp k') (hf : Frame ((setupOffs p k).map fun a => ⟨at' S a, 4⟩) m m') :
    LaneSet p m' S kp k' := by
  have := hz.n32
  have hA : ∀ off, 16 ≤ off → off ≤ 28 → fA p m' S k' off = fA p m S k' off := fun off h₁ h₂ =>
    keep4 hf (fun a ha => (setupOffs_far hz hk hk' a ha off h₁ h₂).1) (by rw [laneA_eq]; omega_using [this, hk, hk', h₂])
  have hB : ∀ off, 16 ≤ off → off ≤ 28 → fB p m' S k' off = fB p m S k' off := fun off h₁ h₂ =>
    keep4 hf (fun a ha => (setupOffs_far hz hk hk' a ha off h₁ h₂).2) (by rw [laneB_eq]; omega_using [this, hk, hk', h₂])
  exact ⟨by rw [hA 20 (by decide) (by decide), hl.a20], by rw [hB 16 (by decide) (by decide), hl.b16],
    by rw [hB 20 (by decide) (by decide), hl.b20], by rw [hB 24 (by decide) (by decide), hl.b24],
    by rw [hB 28 (by decide) (by decide), hl.b28]⟩

/-- Ranges of lanes apart. -/
local macro "lane_far" : tactic => `(tactic| (simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, laneA_eq, laneB_eq]; omega))

local macro "lane_bnd" : tactic => `(tactic| (simp only [laneA_eq, laneB_eq]; omega))

theorem setupLane_ok (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {k : Nat} (hk : k < 4)
    {t : State} (hb : Base p stk4 σ S sig kp t) (hl : ∀ k' < k, LaneSet p t.mem S kp k') :
    WP isa (.block (Wots.kpK k ++ setFieldR .ebx (Layout.laneA k + (L p).adrsOff + 20) .ecx ++
      setFieldR .ebx (Layout.laneB k + (L p).adrsOff + 20) .ecx ++
      setField .ebx (Layout.laneB k + (L p).adrsOff + 16) 1 ++ setField .ebx (Layout.laneB k + (L p).adrsOff + 24) 0 ++
      setField .ebx (Layout.laneB k + (L p).adrsOff + 28) 0)) t
      (fun t' => (Base p stk4 σ S sig kp t' ∧ ∀ k' < k + 1, LaneSet p t'.mem S kp k') ∧
        (∀ g, g ≠ .eax → g ≠ .ecx → t'.gpr g = t.gpr g) ∧
        Frame ((setupOffs p k).map fun a => (⟨at' S a, 4⟩ : Region)) t.mem t'.mem) := by
  have hn := hz.n32
  have hkp := hE.kp_lt hz
  have ht := setupOffs_tail hz hk
  simp only [Wots.kpK, Wots.aKp, argAt, at_, List.append_assoc, List.cons_append, List.nil_append, Layout.adrsOff]
  refine wp_ldm (B := σ.gpr .esp - 16) (o := 20) hb.esp (by rw [arg_addr0]; exact hb.argIn hE (by decide))
    fun t₁ u₁ => wp_addi fun t₂ u₂ => ?_
  have hr10 : t₂.gpr .ecx = BitVec.ofNat 32 (kp + k) := by
    rw [u₂.gpr, u₁.gpr, arg_addr0, hb.arg hE hz (by decide), hE.arg0, ← BitVec.ofNat_add]
  have hb₂ : Base p stk4 σ S sig kp t₂ := hb.regs (by rw [u₂.mem, u₁.mem]) (by rw [u₂.rd, u₁.rd])
    (by rw [u₂.wr, u₁.wr]) (by rw [u₂.other _ (by decide), u₁.other _ (by decide)])
    (by rw [u₂.other _ (by decide), u₁.other _ (by decide)])
  have hv : (t₂.gpr .ecx).toNat = kp + k := by
    rw [hr10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hkp, hk])]
  rw [← List.append_nil (setField .ebx (Layout.laneB k + p.n + 28) 0)]
  refine setFieldR_base hE hb₂ (ht _ (by simp [setupOffs])) fun t₃ b₃ g₃ y₃ f₃ => ?_
  have hr3 : t₃.gpr .ecx = t₂.gpr .ecx := g₃ _ (by decide)
  refine setFieldR_base hE b₃ (ht _ (by simp [setupOffs])) fun t₄ b₄ g₄ y₄ f₄ => ?_
  refine setField_base hE b₄ (ht _ (by simp [setupOffs])) (by decide) fun t₅ b₅ g₅ y₅ f₅ => ?_
  refine setField_base hE b₅ (ht _ (by simp [setupOffs])) (by decide) fun t₆ b₆ g₆ y₆ f₆ => ?_
  refine setField_base hE b₆ (ht _ (by simp [setupOffs])) (by decide) fun t₇ b₇ g₇ y₇ f₇ => ?_
  rw [hr3, hv] at y₄
  rw [hv] at y₃
  have hf : Frame ((setupOffs p k).map fun a => (⟨at' S a, 4⟩ : Region)) t.mem t₇.mem := by
    have := frame_cat (frame_cat (frame_cat (frame_cat f₃ f₄) f₅) f₆) f₇
    rw [u₂.mem, u₁.mem] at this; exact this
  refine WP.block_nil ⟨⟨b₇, ?_⟩, fun g h₁ h₂ => ?_, hf⟩
  · intro k' hk'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt' | rfl
    · exact (hl k' hlt').keep hz hk hlt' hf
    · have far : ∀ (as : List Nat) {m m' : Mem}, Frame (as.map fun a => (⟨at' S a, 4⟩ : Region)) m m' →
          ∀ b, (∀ a ∈ as, (a + 4 ≤ b ∨ b + 4 ≤ a) ∧ a + 4 ≤ 65536) → b + 4 ≤ 65536 →
          bytesAt m' (at' S b) 4 = bytesAt m (at' S b) 4 := fun _ _ _ hf' _ h hb' => keep4 hf' h hb'
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [fA, far [Layout.laneB k' + p.n + 20, Layout.laneB k' + p.n + 16, Layout.laneB k' + p.n + 24,
          Layout.laneB k' + p.n + 28] (frame_cat (frame_cat (frame_cat f₄ f₅) f₆) f₇) _ (by lane_far) (by lane_bnd), y₃]
      · rw [fB, far [Layout.laneB k' + p.n + 24, Layout.laneB k' + p.n + 28] (frame_cat f₆ f₇) _ (by lane_far)
          (by lane_bnd), y₅]
      · rw [fB, far [Layout.laneB k' + p.n + 16, Layout.laneB k' + p.n + 24, Layout.laneB k' + p.n + 28]
          (frame_cat (frame_cat f₅ f₆) f₇) _ (by lane_far) (by lane_bnd), y₄]
      · rw [fB, far [Layout.laneB k' + p.n + 28] f₇ _ (by lane_far) (by lane_bnd), y₆]
      · rw [fB, y₇]
  · rw [g₇ g h₁, g₆ g h₁, g₅ g h₁, g₄ g h₁, g₃ g h₁, u₂.other _ h₂, u₁.other _ h₂]

/-- What holds after the setup. -/
structure SetupPost (p : Params) (stk4 : Nat) (σ : State) (S sig : Addr) (kp : Nat) (t : State) : Prop where
  base : Base p stk4 σ S sig kp t
  esi : t.gpr .esi = 0
  lanes : ∀ k < 4, LaneSet p t.mem S kp k
  scr : Frame [⟨S, Layout.oSigTmp⟩] (P0 σ).mem t.mem

theorem setup_ok (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) :
    WP isa (.block (Wots.setup (L p))) (P0 σ) (SetupPost p stk4 σ S sig kp) := by
  have hn := hz.n32
  have hsub : ∀ {a l : Nat}, a + l ≤ Layout.oSigTmp → Region.Sub ⟨at' S a, l⟩ ⟨S, Layout.oSigTmp⟩ :=
    fun h => Offset.sub_base S h
  rw [Wots.setup]
  refine WP.block_append (WP.mono (wp_range_flatMap 4 (P := fun j t =>
      (Base p stk4 σ S sig kp t ∧ ∀ k' < j, LaneSet p t.mem S kp k') ∧ Frame [⟨S, Layout.oSigTmp⟩] (P0 σ).mem t.mem)
    ⟨⟨base_P0, fun _ h => absurd h (by omega_using [])⟩, Frame.refl _ _⟩
    fun j hj t ht => WP.mono (setupLane_ok hE hz hj ht.1.1 ht.1.2) fun t' h => ⟨h.1, ht.2.trans (h.2.2.sub fun r hr => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      refine ⟨_, List.mem_singleton_self _, hsub ?_⟩
      simp only [setupOffs, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp only [laneA_eq, laneB_eq, oSigTmp_eq] <;>
        omega_using [hj, hn])⟩) fun t ht => ?_)
  refine wp_movi fun t' u => WP.block_nil ⟨ht.1.1.regs u.mem u.rd u.wr (u.other _ (by decide)) (u.other _ (by decide)),
    by rw [u.gpr], by rw [u.mem]; exact ht.1.2, by rw [u.mem]; exact ht.2⟩

/-! ## Bytes, split -/

theorem bytesAt_split (m : Mem) (S : Addr) (a x y : Nat) :
    bytesAt m (at' S a) (x + y) = bytesAt m (at' S a) x ++ bytesAt m (at' S (a + x)) y := by
  rw [Proof.MlKem.bytesAt_add, Offset.add_add]

/-- A lane's `PK.seed`, address and message. -/
theorem lane_msg (m : Mem) (S : Addr) (b n L : Nat) :
    bytesAt m (at' S b) (n + 32 + L) = bytesAt m (at' S b) n ++ (bytesAt m (at' S (b + n)) 16 ++
      (bytesAt m (at' S (b + n + 16)) 4 ++ (bytesAt m (at' S (b + n + 20)) 4 ++ (bytesAt m (at' S (b + n + 24)) 4 ++
        (bytesAt m (at' S (b + n + 28)) 4 ++ bytesAt m (at' S (b + n + 32)) L))))) := by
  rw [show n + 32 + L = n + (16 + (4 + (4 + (4 + (4 + L))))) by omega_using [], bytesAt_split, bytesAt_split,
    bytesAt_split, bytesAt_split, bytesAt_split, bytesAt_split]

/-! ## The lanes of `A` -/

/-- `l` bytes at `off` (from 16) after lane `k`'s `PK.seed` in `A`. -/
abbrev la (p : Params) (m : Mem) (S : Addr) (k off l : Nat) : List Byte :=
  bytesAt m (at' S (Layout.laneA k + p.n + off)) l

/-- Lane `k` of `A`: the type `ty`, key pair `κ`, chain `c`, hash `h`, message `M`. -/
structure LaneA (p : Params) (m : Mem) (S : Addr) (k ty κ c h : Nat) (M : List Byte) : Prop where
  f16 : la p m S k 16 4 = toByte ty 4
  f20 : la p m S k 20 4 = toByte κ 4
  f24 : la p m S k 24 4 = toByte c 4
  f28 : la p m S k 28 4 = toByte h 4
  msg : la p m S k 32 p.n = M

/-- A range of lane `k₂` that a change of a range of lane `k₁` leaves. -/
theorem la_keep (hz : Sz p) {m m' : Mem} {S : Addr} {k₁ o₁ l₁ k₂ o₂ l₂ : Nat}
    (hf : Frame [⟨at' S (Layout.laneA k₁ + p.n + o₁), l₁⟩] m m') (hk₁ : k₁ < 4) (hk₂ : k₂ < 4)
    (h₁ : 16 ≤ o₁) (h₁' : o₁ + l₁ ≤ p.n + 32) (h₂ : 16 ≤ o₂) (h₂' : o₂ + l₂ ≤ p.n + 32)
    (h : k₁ ≠ k₂ ∨ o₁ + l₁ ≤ o₂ ∨ o₂ + l₂ ≤ o₁) : la p m' S k₂ o₂ l₂ = la p m S k₂ o₂ l₂ := by
  have hn := hz.n32
  exact keepScr hf (by rw [laneA_eq, laneA_eq]; omega_using [h, hk₁, hk₂, h₁, h₁', h₂, h₂', hn])
    (by rw [laneA_eq]; omega_using [hk₁, h₁', hn]) (by rw [laneA_eq]; omega_using [hk₂, h₂', hn])

/-- The fields and message of lane `k`, after its `PK.seed` and `a16`. -/
abbrev laneR (p : Params) (S : Addr) (k : Nat) : Region := ⟨at' S (Layout.laneA k + p.n + 16), p.n + 16⟩

theorem LaneA.keep (hz : Sz p) {m m' : Mem} {S : Addr} {k k' ty κ c h : Nat} {M : List Byte}
    (hl : LaneA p m S k' ty κ c h M) (hf : Frame [laneR p S k] m m') (hk : k < 4) (hk' : k' < 4) (hne : k ≠ k') :
    LaneA p m' S k' ty κ c h M := by
  have hn := hz.n32
  have e : ∀ o l, 16 ≤ o → o + l ≤ p.n + 32 → la p m' S k' o l = la p m S k' o l := fun o l h₁ h₂ =>
    la_keep hz (o₁ := 16) hf hk hk' (by omega_using []) (by omega_using []) h₁ h₂ (Or.inl hne)
  exact ⟨by rw [e 16 4 (by omega_using []) (by omega_using [hn]), hl.f16],
    by rw [e 20 4 (by omega_using []) (by omega_using [hn]), hl.f20],
    by rw [e 24 4 (by omega_using []) (by omega_using [hn]), hl.f24],
    by rw [e 28 4 (by omega_using []) (by omega_using [hn]), hl.f28],
    by rw [e 32 p.n (by omega_using []) (by omega_using []), hl.msg]⟩

theorem laneR_tail (hz : Sz p) {k : Nat} (hk : k < 4) (stk4 : Nat) (σ : State) (S sig : Addr) (kp : Nat) :
    ∃ R ∈ wch p stk4 σ S sig kp, Region.Sub (laneR p S k) R := by
  have hn := hz.n32
  refine ⟨_, tailA_mem k hk stk4 σ S sig kp, ?_⟩
  have e := sub_tailA (p := p) (S := S) (k := k) (a := p.n + 16) (l := p.n + 16) (by omega_using [])
    (by rw [strideA_eq]; omega_using [hn])
  rwa [← Nat.add_assoc] at e

/-- A range of lane `k` is in `laneR`. -/
theorem la_sub {S : Addr} {k o l : Nat} (h₁ : 16 ≤ o) (h₂ : o + l ≤ p.n + 32) :
    Region.Sub ⟨at' S (Layout.laneA k + p.n + o), l⟩ (laneR p S k) := by
  have e : at' S (Layout.laneA k + p.n + o) = at' S (Layout.laneA k + p.n + 16) + BitVec.ofNat 64 (o - 16) := by
    rw [Offset.add_add, show Layout.laneA k + p.n + 16 + (o - 16) = Layout.laneA k + p.n + o by omega_using [h₁]]
  rw [e]; exact Offset.sub_base _ (by omega_using [h₁, h₂])

/-- The message of lane `k` of `A` to `thash4`. -/
theorem laneA_msg {m : Mem} (henv : Env p m S pkSeed a16) {k ty κ c h : Nat} {M : List Byte} (hk : k < 4)
    (hl : LaneA p m S k ty κ c h M) :
    bytesAt m (at' S (Layout.laneA k)) (2 * p.n + 32) = pkSeed ++ fld a16 ty κ c h ++ M := by
  rw [show 2 * p.n + 32 = p.n + 32 + p.n by omega_using [], lane_msg, henv.seedA k hk, henv.adrsA k hk]
  obtain ⟨f16, f20, f24, f28, fm⟩ := hl
  simp only [la] at f16 f20 f24 f28 fm
  rw [f16, f20, f24, f28, fm]
  simp only [fld, List.append_assoc]

theorem LaneA.set16 (hz : Sz p) {m m' : Mem} {S : Addr} {k ty κ c h ty' : Nat} {M : List Byte} (hk : k < 4)
    (hl : LaneA p m S k ty κ c h M) (hf : Frame [⟨at' S (Layout.laneA k + p.n + 16), 4⟩] m m')
    (hy : la p m' S k 16 4 = toByte ty' 4) : LaneA p m' S k ty' κ c h M := by
  have hn := hz.n32
  have K := fun {o l : Nat} (h₂ : 16 ≤ o) (h₂' : o + l ≤ p.n + 32) (h : 16 + 4 ≤ o) =>
    la_keep hz (o₁ := 16) (l₁ := 4) hf hk hk (by omega_using []) (by omega_using [hn]) h₂ h₂' (Or.inr (Or.inl h))
  exact ⟨hy, by rw [K (by decide) (by omega_using [hn]) (by decide)]; exact hl.f20,
    by rw [K (by decide) (by omega_using [hn]) (by decide)]; exact hl.f24,
    by rw [K (by decide) (by omega_using [hn]) (by decide)]; exact hl.f28,
    by rw [K (by decide) (by omega_using []) (by decide)]; exact hl.msg⟩

theorem LaneA.set28 (hz : Sz p) {m m' : Mem} {S : Addr} {k ty κ c h h' : Nat} {M : List Byte} (hk : k < 4)
    (hl : LaneA p m S k ty κ c h M) (hf : Frame [⟨at' S (Layout.laneA k + p.n + 28), 4⟩] m m')
    (hy : la p m' S k 28 4 = toByte h' 4) : LaneA p m' S k ty κ c h' M := by
  have hn := hz.n32
  have K := fun {o l : Nat} (h₂ : 16 ≤ o) (h₂' : o + l ≤ p.n + 32) (h : o + l ≤ 28 ∨ 28 + 4 ≤ o) =>
    la_keep hz (o₁ := 28) (l₁ := 4) hf hk hk (by omega_using []) (by omega_using [hn]) h₂ h₂' (Or.inr (Or.symm h))
  exact ⟨by rw [K (by decide) (by omega_using [hn]) (by decide)]; exact hl.f16,
    by rw [K (by decide) (by omega_using [hn]) (by decide)]; exact hl.f20,
    by rw [K (by decide) (by omega_using [hn]) (by decide)]; exact hl.f24, hy,
    by rw [K (by decide) (by omega_using []) (.inr (by decide))]; exact hl.msg⟩

/-- A lane through a change of a field of another lane. -/
theorem LaneA.keep' (hz : Sz p) {m m' : Mem} {S : Addr} {k k' ty κ c h o l : Nat} {M : List Byte}
    (hl : LaneA p m S k' ty κ c h M) (hf : Frame [⟨at' S (Layout.laneA k + p.n + o), l⟩] m m') (hk : k < 4)
    (hk' : k' < 4) (hne : k ≠ k') (ho : 16 ≤ o) (hol : o + l ≤ p.n + 32) : LaneA p m' S k' ty κ c h M :=
  hl.keep hz (hf.sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, List.mem_singleton_self _, la_sub ho hol⟩) hk hk' hne

/-! ## The chains, in the specification -/

theorem a16_length {m : Mem} (henv : Env p m S pkSeed a16) : a16.length = 16 := by
  rw [← henv.adrsA 0 (by decide), Proof.MlKem.bytesAt_length]

theorem pk_length {m : Mem} (henv : Env p m S pkSeed a16) : pkSeed.length = p.n := by
  rw [← henv.seedA 0 (by decide), Proof.MlKem.bytesAt_length]

/-- The value chain `i` of lane `k` holds after `j` steps. -/
abbrev cv (p : Params) (skSeed pkSeed a16 : List Byte) (kp k i j : Nat) : List Byte :=
  wotsChainAt p skSeed pkSeed a16 (kp + k) i j

/-- The private key value. -/
theorem chainAt_zero (hz : Sz p) (h16 : a16.length = 16) (hpk : pkSeed.length = p.n) {κ : Nat} (hκ : κ < 2 ^ 32)
    (i : Nat) :
    wotsChainAt p skSeed pkSeed a16 κ i 0 = (famOf p).th pkSeed (pkSeed ++ fld a16 WOTS_PRF κ i 0 ++ skSeed) p.n := by
  simp only [wotsChainAt, chain, List.range_zero, List.foldl_nil]
  rw [VG.Proof.SlhDsa.wotsAdrs_fld h16, VG.Proof.SlhDsa.wotsSkAdrs_fld h16 _ _ _ _ hκ,
    VG.Proof.SlhDsa.setChainAddress_fld h16, hz.fam.tw.prf _ _ _ hpk (VG.Proof.SlhDsa.fld_length h16 _ _ _ _)]

/-- A step of the chain: `F` with the hash address `j`. -/
theorem chainAt_succ (hz : Sz p) (h16 : a16.length = 16) (hpk : pkSeed.length = p.n) (κ i j : Nat) :
    wotsChainAt p skSeed pkSeed a16 κ i (j + 1) =
      (famOf p).th pkSeed (pkSeed ++ fld a16 WOTS_HASH κ i j ++ wotsChainAt p skSeed pkSeed a16 κ i j) p.n := by
  simp only [wotsChainAt, chain, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.zero_add]
  rw [VG.Proof.SlhDsa.wotsAdrs_fld h16, VG.Proof.SlhDsa.setChainAddress_fld h16,
    VG.Proof.SlhDsa.setHashAddress_fld h16, hz.fam.tw.F _ _ _ hpk (VG.Proof.SlhDsa.fld_length h16 _ _ _ _)]

/-! ## Writes in a lane of `A`, with `Base` -/

theorem tailA_of (hz : Sz p) {k o : Nat} (hk : k < 4) (h₁ : 16 ≤ o) (h₂ : o ≤ 28) : InTail p (Layout.laneA k + p.n + o) :=
  ⟨k, hk, Or.inl ⟨by omega_using [h₁], by rw [strideA_eq]; have := hz.n32; omega_using [h₂, this]⟩⟩

/-- A copy into lane `k`'s message, from `ebx + src`, with `Base`. -/
theorem copyA_base (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {t : State}
    (hb : Base p stk4 σ S sig kp t) {k src : Nat} (hk : k < 4) (hsrc : src + p.n ≤ 65536)
    (hd : Region.Disjoint ⟨at' S (Layout.laneA k + p.n + 32), p.n⟩ ⟨at' S src, p.n⟩) {Q : State → Prop}
    (kk : ∀ t', Base p stk4 σ S sig kp t' → (∀ g, g ≠ .eax → t'.gpr g = t.gpr g) →
      la p t'.mem S k 32 p.n = bytesAt t.mem (at' S src) p.n →
      Frame [⟨at' S (Layout.laneA k + p.n + 32), p.n⟩] t.mem t'.mem → Q t') :
    WP isa (.block (copyWords .ebx (Layout.laneA k + (L p).msgOff) .ebx src (p.n / 4))) t Q := by
  have hn := hz.n32
  have h4 := hz.n4
  have hk' : Layout.laneA k + p.n + 32 + p.n ≤ 3808 := by rw [laneA_eq]; omega_using [hk, hn]
  refine WP.mono (copyWords_ok (s := t) (by decide) (by decide) hb.ebx hb.ebx
    (D := at' S (Layout.laneA k + p.n + 32)) (A := at' S src) (fun j hj => ?_) (fun j hj => ?_)
    (fun j hj => ?_) (fun j hj => ?_) (by rw [h4]; exact hd) (by omega_using [h4, hn])) fun t' c => ?_
  · rw [hE.addr_S (by simp only [Layout.msgOff]; omega_using [hj, h4, hk']), Offset.add_add]
    simp only [Layout.msgOff, Nat.add_assoc]
  · rw [hE.addr_S (by omega_using [hj, h4, hsrc]), Offset.add_add]
  · rw [Offset.add_add]; exact hE.inScr hb.wr (by omega_using [hj, h4, hk'])
  · rw [Offset.add_add]; exact hE.inScr' hb.wr (by omega_using [hj, h4, hsrc])
  rw [h4] at c
  obtain ⟨R, hR, hs⟩ := laneR_tail hz hk stk4 σ S sig kp
  refine kk t' (hb.ofFrame c.rd c.wr (c.gpr _ (by decide)) (c.gpr _ (by decide)) c.frame
    (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨R, hR, fun x hx => hs x (la_sub (by omega_using []) (by omega_using []) x hx)⟩))
    c.gpr (bytesAt_ext fun q hq => c.bytes q hq) c.frame

/-- Lane `k` of `A` for `PRF`. -/
theorem prfLane_ok (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {k i : Nat} (hk : k < 4)
    (hi : i < 2 ^ 32) {t : State} (hb : Base p stk4 σ S sig kp t) (hr : t.gpr .esi = BitVec.ofNat 32 i) :
    WP isa (.block (Wots.prfLane (L p) k)) t (fun t' => Base p stk4 σ S sig kp t' ∧
      (∀ g, g ≠ .eax → t'.gpr g = t.gpr g) ∧
      la p t'.mem S k 16 4 = toByte WOTS_PRF 4 ∧ la p t'.mem S k 24 4 = toByte i 4 ∧
      la p t'.mem S k 28 4 = toByte 0 4 ∧ la p t'.mem S k 32 p.n = skSeed ∧
      la p t'.mem S k 20 4 = la p t.mem S k 20 4 ∧ Frame [laneR p S k] t.mem t'.mem) := by
  have hn := hz.n32
  simp only [Wots.prfLane, Layout.adrsOff]
  refine setField_base hE hb (tailA_of hz hk (by decide) (by decide)) (by decide) fun t₁ b₁ g₁ y₁ f₁ => ?_
  refine setFieldR_base hE b₁ (tailA_of hz hk (by decide) (by decide)) fun t₂ b₂ g₂ y₂ f₂ => ?_
  refine setField_base hE b₂ (tailA_of hz hk (by decide) (by decide)) (by decide) fun t₃ b₃ g₃ y₃ f₃ => ?_
  refine copyA_base hE hz b₃ hk (src := Layout.oSkSeed) (by rw [oSkSeed_eq]; omega_using [hn])
    (Entry.dscr (Or.inr (by rw [laneA_eq, oSkSeed_eq]; omega_using [hn])) (by rw [laneA_eq]; omega_using [hk, hn])
      (by rw [oSkSeed_eq]; omega_using [hn])) fun t₄ b₄ g₄ y₄ f₄ => ?_
  have hv : (t₁.gpr .esi).toNat = i := by rw [g₁ _ (by decide), hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
  rw [hv] at y₂
  have K := fun {m m' : Mem} {o₁ l₁ o₂ l₂ : Nat} (hf : Frame [⟨at' S (Layout.laneA k + p.n + o₁), l₁⟩] m m')
    (h₁ : 16 ≤ o₁) (h₁' : o₁ + l₁ ≤ p.n + 32) (h₂ : 16 ≤ o₂) (h₂' : o₂ + l₂ ≤ p.n + 32)
    (h : o₁ + l₁ ≤ o₂ ∨ o₂ + l₂ ≤ o₁) => la_keep hz hf hk hk h₁ h₁' h₂ h₂' (Or.inr h)
  refine ⟨b₄, fun g hg => by rw [g₄ g hg, g₃ g hg, g₂ g hg, g₁ g hg], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [K f₄ (by omega_using []) (by omega_using []) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₃ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₂ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using [])]
    exact y₁
  · rw [K f₄ (by omega_using []) (by omega_using []) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₃ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using [])]
    exact y₂
  · rw [K f₄ (by omega_using []) (by omega_using []) (by omega_using []) (by omega_using [hn]) (by omega_using [])]
    exact y₃
  · rw [y₄]; exact b₃.sk hE hz
  · rw [K f₄ (by omega_using []) (by omega_using []) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₃ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₂ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₁ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using [])]
  · have s : ∀ {o l : Nat}, 16 ≤ o → o + l ≤ p.n + 32 → ∀ r ∈ [(⟨at' S (Layout.laneA k + p.n + o), l⟩ : Region)],
        ∃ R ∈ [laneR p S k], Region.Sub r R := fun h₁ h₂ r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, List.mem_singleton_self _, la_sub h₁ h₂⟩
    exact (((f₁.sub (s (by omega_using []) (by omega_using [hn]))).trans (f₂.sub (s (by omega_using [])
      (by omega_using [hn])))).trans (f₃.sub (s (by omega_using []) (by omega_using [hn])))).trans
      (f₄.sub (s (by omega_using []) (by omega_using [])))

end VG.Proof.SlhDsa.X86.Wots4

/-! ## The masked capture

At step `j` of chain `i`, the capture XORs each lane's value into chain `i`
of the signature under a mask that is all ones exactly if the lane's key
pair is `idx` and `j` is digit `i` (`capLane_ok`, `mask_eq`), so that the
signature's chain `i` gets the value of the key pair `idx` after `j`
steps if `j` is the digit, and keeps what it held otherwise
(`capture_ok`).
-/

namespace VG.Proof.SlhDsa.X86.Wots4

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86
open VG.Proof.MlKem.X86 (P0 E0 frameR P0_esp P0_wr)

variable {p : Params} {stk4 : Nat} {σ : State} {S sig : Addr} {kp idx : Nat} {pkSeed a16 skSeed : List Byte}

/-- Chain `i` of the signature. -/
abbrev sigC (p : Params) (m : Mem) (sig : Addr) (i : Nat) : List Byte := bytesAt m (sig + BitVec.ofNat 64 (i * p.n)) p.n

/-- Whether the signature's key pair is one of the four. -/
abbrev InR (kp idx : Nat) : Prop := kp ≤ idx ∧ idx < kp + 4

theorem ofNat32_eq_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 32 a = BitVec.ofNat 32 b ↔ a = b :=
  ⟨fun h => by
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this,
   fun h => by rw [h]⟩

theorem toNat_ofNat32_lt {a : Nat} (h : a < 2 ^ 31) : (BitVec.ofNat 32 a).toNat < 2 ^ 31 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [h])]; exact h

/-- The masked copy of lane `k`'s value into chain `i` of the signature (at `ebp`). -/
theorem capLane_ok (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {k i j : Nat} {D : BitVec 32}
    (hk : k < 4) (hi : i < p.len) (hj : j < 2 ^ 31) (hD : D.toNat < 2 ^ 31) {t : State}
    (hb : Base p stk4 σ S sig kp t) (hdx : t.gpr .edx = BitVec.ofNat 32 j ^^^ D)
    (hbp : t.gpr .ebp = BitVec.ofNat 32 (i * p.n) + arg σ 1) :
    WP isa (.block (Wots.captureLane (L p) k)) t (fun t' => Base p stk4 σ S sig kp t' ∧
      (∀ g, g ≠ .eax → g ≠ .ecx → t'.gpr g = t.gpr g) ∧
      sigC p t'.mem sig i = (if kp + k = idx ∧ j = D.toNat then la p t.mem S k 32 p.n else sigC p t.mem sig i) ∧
      Frame [⟨sig + BitVec.ofNat 64 (i * p.n), p.n⟩] t.mem t'.mem) := by
  have hn := hz.n32
  have hkp := hE.kp_lt hz
  have h4 := hz.n4
  have hlen := chain_le hi
  have hm₀ : ∀ {u : State}, u.mem = t.mem → Base p stk4 σ S sig kp u → u.mem.readW (argAddr σ 2) 32 = arg σ 2 :=
    fun e hu => hu.arg hE hz (by decide)
  simp only [Wots.captureLane, Wots.aKp, Wots.aIdx, argAt, at_, List.cons_append, List.nil_append]
  refine wp_ldm (B := σ.gpr .esp - 16) (o := 20) hb.esp (by rw [arg_addr0]; exact hb.argIn hE (by decide))
    fun t₁ u₁ => wp_addi fun t₂ u₂ => ?_
  have hb₂ : Base p stk4 σ S sig kp t₂ := hb.regs (by rw [u₂.mem, u₁.mem]) (by rw [u₂.rd, u₁.rd])
    (by rw [u₂.wr, u₁.wr]) (by rw [u₂.other _ (by decide), u₁.other _ (by decide)])
    (by rw [u₂.other _ (by decide), u₁.other _ (by decide)])
  refine wp_xorm (B := σ.gpr .esp - 16) (o := 28) hb₂.esp (by rw [arg_addr2]; exact hb₂.argIn hE (by decide))
    fun t₃ u₃ => wp_or fun t₄ u₄ => wp_subi fun t₅ u₅ _ _ => wp_shr (by decide) fun t₆ u₆ _ =>
      wp_movi fun t₇ u₇ => wp_sub fun t₈ u₈ _ => ?_
  have hg : ∀ g, g ≠ .eax → g ≠ .ecx → t₈.gpr g = t.gpr g := fun g h₁ h₂ => by
    rw [u₈.other _ h₂, u₇.other _ h₂, u₆.other _ h₁, u₅.other _ h₁, u₄.other _ h₁, u₃.other _ h₁, u₂.other _ h₁,
      u₁.other _ h₁]
  have hm₈ : t₈.mem = t.mem := by rw [u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have hb₈ : Base p stk4 σ S sig kp t₈ := hb.regs hm₈ (by rw [u₈.rd, u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd])
    (by rw [u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]) (hg _ (by decide) (by decide))
    (hg _ (by decide) (by decide))
  let P := kp + k = idx ∧ j = D.toNat
  have hmask : t₈.gpr .ecx = if decide P then BitVec.allOnes 32 else 0 := by
    have a2 : t₂.gpr .eax = BitVec.ofNat 32 (kp + k) := by
      rw [u₂.gpr, u₁.gpr, arg_addr0, hb.arg hE hz (by decide), hE.arg0, ← BitVec.ofNat_add]
    have a3 : t₃.gpr .eax = BitVec.ofNat 32 (kp + k) ^^^ BitVec.ofNat 32 idx := by
      rw [u₃.gpr, a2, arg_addr2, hb₂.arg hE hz (by decide), hE.arg2]
    have a4 : t₄.gpr .eax = (BitVec.ofNat 32 (kp + k) ^^^ BitVec.ofNat 32 idx) ||| (BitVec.ofNat 32 j ^^^ D) := by
      rw [u₄.gpr, a3, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hdx]
    have a6 : t₆.gpr .eax = ((((BitVec.ofNat 32 (kp + k) ^^^ BitVec.ofNat 32 idx) |||
        (BitVec.ofNat 32 j ^^^ D)) - 1) >>> 31) := by
      rw [u₆.gpr, u₅.gpr, a4]
    rw [u₈.gpr, u₇.gpr, u₇.other _ (by decide), a6,
      mask_eq (toNat_ofNat32_lt (by omega_using [hkp, hk])) (toNat_ofNat32_lt (by have := hE.idx30; omega_using [this]))
        (toNat_ofNat32_lt hj) hD]
    have e : (BitVec.ofNat 32 (kp + k) = BitVec.ofNat 32 idx ∧ BitVec.ofNat 32 j = D) ↔ P := by
      rw [ofNat32_eq_iff (by omega_using [hkp, hk]) (by have := hE.idx30; omega_using [this])]
      refine and_congr Iff.rfl ⟨fun h => by rw [← h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hj])],
        fun h => by rw [h, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
    by_cases c : P
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (e.mpr c)), decide_eq_true c]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => c (e.mp h))), decide_eq_false c]; rfl
  have hbp₈ : t₈.gpr .ebp = BitVec.ofNat 32 (i * p.n) + arg σ 1 := by rw [hg _ (by decide) (by decide), hbp]
  have hsig : ∀ w < p.n / 4, addr (BitVec.ofNat 32 (i * p.n) + arg σ 1) (4 * w) =
      sig + BitVec.ofNat 64 (i * p.n) + BitVec.ofNat 64 (4 * w) := fun w hw => by
    rw [BitVec.add_comm, hE.addr_sig (by omega_using [hw, h4, hlen]), Offset.add_add]
  have hlane : ∀ w < p.n / 4, addr (σ.gpr .ebx) (Layout.laneA k + (L p).msgOff + 4 * w) =
      at' S (Layout.laneA k + p.n + 32) + BitVec.ofNat 64 (4 * w) := fun w hw => by
    rw [hE.addr_S (by simp only [Layout.msgOff]; rw [laneA_eq]; omega_using [hw, h4, hn, hk]), Offset.add_add]
    simp only [Layout.msgOff, Nat.add_assoc]
  change WP isa (.block ((List.range (p.n / 4)).flatMap (selWord .ebp .ebx (Layout.laneA k + (L p).msgOff)))) t₈ _
  refine WP.mono (selWords_ok (s := t₈) (by decide) (by decide) hbp₈ hb₈.ebx hmask hsig hlane
    (fun w hw => by rw [Offset.add_add]; exact hE.inSig hb₈.wr (by omega_using [hw, h4, hlen]) (by decide))
    (fun w hw => by rw [Offset.add_add]; exact hE.inScr' hb₈.wr (by rw [laneA_eq]; omega_using [hw, h4, hn, hk]))
    (by rw [h4]; exact hE.dsig (by omega_using [hlen]) (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk, hn]))
    (by omega_using [h4, hn])) fun t' c => ?_
  rw [h4] at c
  refine ⟨hb₈.ofFrame c.rd c.wr (c.gpr _ (by decide)) (c.gpr _ (by decide)) c.frame (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨⟨sig, p.len * p.n⟩, by simp [wch], Offset.sub_base _ (by omega_using [hlen])⟩),
    fun g h₁ h₂ => by rw [c.gpr g h₁, hg g h₁ h₂], ?_, by rw [← hm₈]; exact c.frame⟩
  by_cases hc : P
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    exact bytesAt_ext fun q hq => by rw [c.bytes q hq, decide_eq_true hc, ite_eq_left_of_eq_true _ _ (eq_self true), hm₈]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    exact bytesAt_ext fun q hq => by rw [c.bytes q hq, decide_eq_false hc, hm₈]; rfl

/-- The capture at step `j` of chain `i`: the signature's chain `i` gets
lane `k`'s value if `kp + k = idx` and `j` is digit `i`. -/
theorem capture_ok (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {i j : Nat} (hi : i < p.len)
    (hj : j < 16) {t : State} (hb : Base p stk4 σ S sig kp t) (hsi : t.gpr .esi = BitVec.ofNat 32 i)
    (hdi : t.gpr .edi = BitVec.ofNat 32 j)
    (hl : ∀ k < 4, la p t.mem S k 32 p.n = cv p skSeed pkSeed a16 kp k i j) :
    WP isa (.block (Wots.capture (L p))) t (fun t' => Base p stk4 σ S sig kp t' ∧
      (∀ g, g ≠ .eax → g ≠ .ecx → g ≠ .edx → g ≠ .ebp → t'.gpr g = t.gpr g) ∧
      sigC p t'.mem sig i = (if InR kp idx ∧ j = digitAt σ.mem S i then
        wotsChainAt p skSeed pkSeed a16 idx i j else sigC p t.mem sig i) ∧
      Frame [⟨sig + BitVec.ofNat 64 (i * p.n), p.n⟩] t.mem t'.mem) := by
  have hn := hz.n32
  have hlen := chain_le hi
  have hdig := hE.dig i hi
  have hl67 := hz.len67
  simp only [Wots.capture]
  refine wp_mov fun t₁ u₁ => wp_add fun t₂ u₂ _ => ?_
  have hcx : t₂.gpr .ecx = σ.gpr .ebx + BitVec.ofNat 32 i := by
    rw [u₂.gpr, u₁.gpr, u₁.other _ (by decide), hb.ebx, hsi]
  refine wp_movzx8 (B := σ.gpr .ebx + BitVec.ofNat 32 i) hcx (by
      rw [hE.addr_Sk (by rw [oDigits_eq]; omega_using [hi, hl67]), u₂.rd, u₂.wr, u₁.rd, u₁.wr]
      exact hE.inScr' hb.wr (by rw [oDigits_eq]; omega_using [hi, hl67]))
    fun t₃ u₃ => wp_mov fun t₄ u₄ => wp_xor fun t₅ u₅ => wp_mov fun t₆ u₆ => ?_
  rw [hE.addr_Sk (by rw [oDigits_eq]; omega_using [hi, hl67]), u₂.mem, u₁.mem, Nat.add_comm i,
    hb.digit hE hz hi] at u₃
  let D : BitVec 32 := (σ.mem (at' S (Layout.oDigits + i))).setWidth 32
  have hD : D.toNat = digitAt σ.mem S i := by
    simp only [D, digitAt, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))
  have hdx : t₆.gpr .edx = BitVec.ofNat 32 j ^^^ D := by
    rw [u₆.other _ (by decide), u₅.gpr, u₄.gpr, u₄.other _ (by decide), u₃.gpr, u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), hdi]
  have hsi₆ : t₆.gpr .ebp = BitVec.ofNat 32 i := by
    rw [u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), hsi]
  refine mulN_ok (n := p.n) hsi₆ fun t₇ u₇ => ?_
  refine wp_addm (B := σ.gpr .esp - 16) (o := 24) (by rw [u₇.other _ (by decide), u₆.other _ (by decide),
      u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), hb.esp])
    (by rw [arg_addr1, u₇.rd, u₇.wr, u₆.rd, u₆.wr, u₅.rd, u₅.wr, u₄.rd, u₄.wr, u₃.rd, u₃.wr, u₂.rd, u₂.wr, u₁.rd, u₁.wr]
        exact hb.argIn hE (by decide)) fun t₈ u₈ => ?_
  have hm₈ : t₈.mem = t.mem := by rw [u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have hg₈ : ∀ g, g ≠ .eax → g ≠ .ecx → g ≠ .edx → g ≠ .ebp → t₈.gpr g = t.gpr g := fun g h₀ h₁ h₂ h₃ => by
    rw [u₈.other _ h₃, u₇.other _ h₃, u₆.other _ h₃, u₅.other _ h₂, u₄.other _ h₂, u₃.other _ h₀, u₂.other _ h₁,
      u₁.other _ h₁]
  have hb₈ : Base p stk4 σ S sig kp t₈ := hb.regs hm₈
    (by rw [u₈.rd, u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd])
    (by rw [u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr])
    (hg₈ _ (by decide) (by decide) (by decide) (by decide)) (hg₈ _ (by decide) (by decide) (by decide) (by decide))
  have hbp : t₈.gpr .ebp = BitVec.ofNat 32 (i * p.n) + arg σ 1 := by
    rw [u₈.gpr, u₇.gpr, arg_addr1, show t₇.mem = t₈.mem from u₈.mem.symm, hb₈.arg hE hz (by decide)]
  have hdx₈ : t₈.gpr .edx = BitVec.ofNat 32 j ^^^ D := by
    rw [u₈.other _ (by decide), u₇.other _ (by decide), hdx]
  have hD31 : D.toNat < 2 ^ 31 := by rw [hD]; omega_using [hdig]
  refine WP.mono (wp_range_flatMap 4 (P := fun K u => Base p stk4 σ S sig kp u ∧
      (∀ g, g ≠ .eax → g ≠ .ecx → u.gpr g = t₈.gpr g) ∧ (∀ k < 4, la p u.mem S k 32 p.n = la p t.mem S k 32 p.n) ∧
      sigC p u.mem sig i = (if ∃ k < K, kp + k = idx ∧ j = D.toNat then wotsChainAt p skSeed pkSeed a16 idx i j
        else sigC p t.mem sig i) ∧ Frame [⟨sig + BitVec.ofNat 64 (i * p.n), p.n⟩] t.mem u.mem)
    ⟨hb₈, fun _ _ _ => rfl, fun k _ => by rw [hm₈], by
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨k, hk, _⟩ => absurd hk (by omega_using []))), hm₈],
      by rw [hm₈]; exact Frame.refl _ _⟩ fun K hK u hu => ?_) fun u hu => ?_
  · refine WP.mono (capLane_ok hE hz (D := D) (i := i) (j := j) hK hi (by omega_using [hj]) hD31 hu.1
      (by rw [hu.2.1 _ (by decide) (by decide), hdx₈])
      (by rw [hu.2.1 _ (by decide) (by decide), hbp])) fun u' hu' => ?_
    have hkeep : ∀ k < 4, la p u'.mem S k 32 p.n = la p u.mem S k 32 p.n := fun k hk =>
      Proof.MlKem.bytesAt_frame hu'.2.2.2 (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (hE.dsig (o := i * p.n) (l := p.n) (a := Layout.laneA k + p.n + 32) (m := p.n) (by omega_using [hlen])
          (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk, hn])).symm) (by omega_using [hn])
    refine ⟨hu'.1, fun g h₁ h₂ => by rw [hu'.2.1 g h₁ h₂, hu.2.1 g h₁ h₂],
      fun k hk => by rw [hkeep k hk, hu.2.2.1 k hk], ?_, hu.2.2.2.2.trans hu'.2.2.2⟩
    rw [hu'.2.2.1]
    by_cases c : kp + K = idx ∧ j = D.toNat
    · rw [ite_eq_left_of_eq_true _ _ (eq_true c), ite_eq_left_of_eq_true _ _ (eq_true ⟨K, by omega_using [], c⟩),
        hu.2.2.1 K hK, hl K hK, cv, c.1]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false c), hu.2.2.2.1]
      have e : (∃ k < K + 1, kp + k = idx ∧ j = D.toNat) ↔ (∃ k < K, kp + k = idx ∧ j = D.toNat) :=
        ⟨fun ⟨k, hk, h⟩ => ⟨k, by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | h'
          · exact h'
          · subst h'; exact absurd h c, h⟩, fun ⟨k, hk, h⟩ => ⟨k, by omega_using [hk], h⟩⟩
      simp only [e]
  · refine ⟨hu.1, fun g h₀ h₁ h₂ h₃ => by rw [hu.2.1 g h₀ h₁, hg₈ g h₀ h₁ h₂ h₃], ?_, hu.2.2.2.2⟩
    rw [hu.2.2.2.1]
    have e : (∃ k < 4, kp + k = idx ∧ j = D.toNat) ↔ (InR kp idx ∧ j = digitAt σ.mem S i) := by
      rw [hD]
      exact ⟨fun ⟨k, hk, h₁, h₂⟩ => ⟨⟨by omega_using [h₁], by omega_using [h₁, hk]⟩, h₂⟩,
        fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨idx - kp, by omega_using [h₁, h₂], by omega_using [h₁], h₃⟩⟩
    simp only [e]

end VG.Proof.SlhDsa.X86.Wots4

/-! ## A chain of the four lanes

The calls of `thash4` (`Base.tc`: what a call needs; `Base.tpost`: what it
leaves), what a chain changes but the lanes of `B` (`AZ`), and the
invariants of a chain and of its steps, with the blocks between the calls
going from one to the next: the private key values (`prfs_ok`, `prfCall`),
the type `WOTS_HASH` (`hashType_ok`), a step's capture and hash addresses
(`stepPre_ok`), its `F` (`stepCall`) and its counter (`stepEnd_ok`), and the
last capture with the chain ends to the lanes of `B` (`chainEnd_ok`).
-/

namespace VG.Proof.SlhDsa.X86.Wots4

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86
open VG.Proof.MlKem.X86 (P0 E0 frameR P0_esp P0_wr)
open VG.Proof.SlhDsa (fld)

variable {p : Params} {stk4 : Nat} {σ : State} {S sig : Addr} {kp idx : Nat} {pkSeed a16 skSeed : List Byte}

/-! ## Calls of `thash4` -/

/-- The lanes a call of `thash4` hashes: `A` or `B`. -/
def Lanes (o st : Nat) : Prop := (o = 3296 ∧ st = 128) ∨ (o = 3808 ∧ st = 2208)

/-- What a call of `thash4` on the lanes at `S + o` changes. -/
def t4ch (n : Nat) (S : Addr) (o st : Nat) (sp : BitVec 32) (stk4 : Nat) : List Region :=
  (List.range 4).map (fun j => ⟨at' S (o + j * st + n + 32), n⟩) ++
    [⟨at' S 0, 1600⟩, ⟨at' S 2368, 32⟩, ⟨at' S Layout.oKeccak, 512⟩, below sp (20 + stk4)]

theorem Entry.dstk_scr (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) :
    Region.Disjoint (below (σ.gpr .esp - 16) (20 + stk4)) ⟨S, scratchLen⟩ := by
  have h := hE.reg.stk_scr
  simp only [scrR, scrA, hE.S_eq] at h
  exact h.sub_left hE.stk_sub

/-- `Base` gives what a call of `thash4` needs. -/
theorem Base.tc (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {t : State}
    (hb : Base p stk4 σ S sig kp t) : TC (famOf p) stk4 t where
  scr := by rw [hb.ebx, hE.S_eq, hb.wr, hE.reg.wr_eq]; simp [scrR, scrA, hE.S_eq]
  fit := by rw [hb.ebx]; exact hE.reg.scr_fit
  room := by
    have h := hE.esp36
    rw [hb.esp, show σ.gpr .esp - 16 = σ.gpr .esp - BitVec.ofNat 32 16 from rfl, sub_toNat (by omega_using [h])]
    omega_using [h]
  stk := by rw [hb.esp, hb.ebx, hE.S_eq]; exact hE.dstk_scr
  tab := ⟨pkSeed, by rw [hb.ebx, hE.S_eq]; exact (hb.env hE hz).rc⟩

theorem t4ch_sub (hz : Sz p) {o st : Nat} (hl : Lanes o st) :
    ∀ r ∈ t4ch p.n S o st (σ.gpr .esp - 16) stk4, ∃ R ∈ wch p stk4 σ S sig kp, Region.Sub r R := by
  have hn := hz.n32
  intro r hr
  simp only [t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl | rfl | rfl
  · rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨_, tailA_mem j hj stk4 σ S sig kp, ?_⟩
      have e := sub_tailA (p := p) (S := S) (k := j) (a := p.n + 32) (l := p.n) (by omega_using [])
        (by rw [strideA_eq]; omega_using [hn])
      rwa [laneA_eq, show 3296 + 128 * j + (p.n + 32) = 3296 + j * 128 + p.n + 32 by omega_using []] at e
    · refine ⟨_, tailB_mem j hj stk4 σ S sig kp, ?_⟩
      have e := sub_tailB (p := p) (S := S) (k := j) (a := p.n + 32) (l := p.n) (by omega_using [])
        (by rw [strideB_eq]; omega_using [hn])
      rwa [laneB_eq, show 3808 + 2208 * j + (p.n + 32) = 3808 + j * 2208 + p.n + 32 by omega_using []] at e
  · exact ⟨⟨S, 1600⟩, by simp [wch, wotsChanges], Offset.sub_base S (by decide)⟩
  · exact ⟨_, by simp [wch, wotsChanges], fun _ h => h⟩
  · exact ⟨_, by simp [wch, wotsChanges], fun _ h => h⟩
  · exact ⟨_, by simp [wch], fun _ h => h⟩

/-- What a call of `thash4` from a state with `Base` leaves. -/
theorem Base.tpost (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {t t' : State}
    (hb : Base p stk4 σ S sig kp t) {o st len : Nat} (hl : Lanes o st)
    (tp : TPost (famOf p) p.n o st len stk4 t t') :
    Base p stk4 σ S sig kp t' ∧ (∀ r ∈ calleeSaved, t'.gpr r = t.gpr r) ∧
      (∀ k < 4, bytesAt t'.mem (at' S (o + k * st + p.n + 32)) p.n =
        (famOf p).th pkSeed (bytesAt t.mem (at' S (o + k * st)) len) p.n) ∧
      Frame (t4ch p.n S o st (σ.gpr .esp - 16) stk4) t.mem t'.mem := by
  have hf : Frame (t4ch p.n S o st (σ.gpr .esp - 16) stk4) t.mem t'.mem := by
    have e : thashChanges (t.gpr .ebx) p.n o st stk4 (t.gpr .esp) = t4ch p.n S o st (σ.gpr .esp - 16) stk4 := by
      simp only [thashChanges, t4ch, sAt, hb.ebx, hb.esp, hE.S_eq]; rfl
    rw [← e]; exact tp.frame
  refine ⟨hb.ofFrame tp.rd tp.wr (tp.cs _ (by simp [calleeSaved])) (tp.cs _ (by simp [calleeSaved])) hf
    (t4ch_sub hz hl), tp.cs, fun k hk => ?_, hf⟩
  have e := tp.out pkSeed (by rw [hb.ebx, hE.S_eq]; exact (hb.env hE hz).rc) k hk
  simp only [sAt, hb.ebx, hE.S_eq] at e
  exact e

/-! ## What a chain changes -/

/-- What a chain changes, but the lanes of `B`. -/
def AZ (p : Params) (stk4 : Nat) (σ : State) (S sig : Addr) (i : Nat) : List Region :=
  (List.range 4).map (laneR p S) ++ [⟨S, 1600⟩, ⟨at' S 2368, 32⟩, ⟨at' S Layout.oKeccak, 512⟩,
    below (σ.gpr .esp - 16) (20 + stk4), ⟨sig + BitVec.ofNat 64 (i * p.n), p.n⟩]

theorem laneR_AZ {k : Nat} (hk : k < 4) (i : Nat) : laneR p S k ∈ AZ p stk4 σ S sig i := by
  simp only [AZ, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl ⟨k, hk, rfl⟩

theorem frame_AZ {rs : List Region} {m m' : Mem} {i : Nat} (hf : Frame rs m m')
    (hs : ∀ r ∈ rs, ∃ R ∈ AZ p stk4 σ S sig i, Region.Sub r R) : Frame (AZ p stk4 σ S sig i) m m' := hf.sub hs

theorem sub_AZ_lanes {i : Nat} :
    ∀ r ∈ (List.range 4).map (laneR p S), ∃ R ∈ AZ p stk4 σ S sig i, Region.Sub r R := by
  intro r hr
  exact ⟨r, List.mem_append_left _ hr, fun _ h => h⟩

theorem sub_AZ_sig {i : Nat} :
    ∀ r ∈ [(⟨sig + BitVec.ofNat 64 (i * p.n), p.n⟩ : Region)], ∃ R ∈ AZ p stk4 σ S sig i, Region.Sub r R := by
  intro r hr; simp only [List.mem_singleton] at hr; subst hr
  exact ⟨_, by simp [AZ], fun _ h => h⟩

theorem sub_AZ_one {i k o l : Nat} (hk : k < 4) (h₁ : 16 ≤ o) (h₂ : o + l ≤ p.n + 32) :
    ∀ r ∈ [(⟨at' S (Layout.laneA k + p.n + o), l⟩ : Region)], ∃ R ∈ AZ p stk4 σ S sig i, Region.Sub r R := by
  intro r hr; simp only [List.mem_singleton] at hr; subst hr
  exact ⟨_, laneR_AZ hk i, la_sub h₁ h₂⟩

/-- `thash4` on `A` changes only `AZ`. -/
theorem sub_AZ_t4 (hz : Sz p) {i : Nat} :
    ∀ r ∈ t4ch p.n S 3296 128 (σ.gpr .esp - 16) stk4, ∃ R ∈ AZ p stk4 σ S sig i, Region.Sub r R := by
  have hn := hz.n32
  intro r hr
  simp only [t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl | rfl | rfl
  · refine ⟨_, laneR_AZ hj i, ?_⟩
    have e := la_sub (p := p) (S := S) (k := j) (o := 32) (l := p.n) (by omega_using []) (by omega_using [])
    rwa [laneA_eq, show 3296 + 128 * j + p.n + 32 = 3296 + j * 128 + p.n + 32 by omega_using []] at e
  · exact ⟨⟨S, 1600⟩, by simp [AZ], Offset.sub_base S (by decide)⟩
  · exact ⟨_, by simp [AZ], fun _ h => h⟩
  · exact ⟨_, by simp [AZ], fun _ h => h⟩
  · exact ⟨_, by simp [AZ], fun _ h => h⟩

/-- A range of the lanes of `B` is apart from `AZ`. -/
theorem B_AZ (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {a l i : Nat} (h₁ : 3808 ≤ a)
    (h₂ : a + l ≤ 12640) (hi : i < p.len) : ∀ r ∈ AZ p stk4 σ S sig i, Region.Disjoint ⟨at' S a, l⟩ r := by
  have hn := hz.n32
  have hlen := chain_le hi
  intro r hr
  simp only [AZ, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨k, hk, rfl⟩ | rfl | rfl | rfl | rfl | rfl
  · exact Entry.dscr (Or.inr (by rw [laneA_eq]; omega_using [hk, hn, h₁])) (by omega_using [h₂])
      (by rw [laneA_eq]; omega_using [hk, hn])
  · exact Offset.disjoint_base S (by omega_using [h₁]) (by omega_using [h₂])
  · exact Entry.dscr (Or.inr (by omega_using [h₁])) (by omega_using [h₂]) (by decide)
  · exact Entry.dscr (Or.inl (by rw [oKeccak_eq]; omega_using [h₂])) (by omega_using [h₂]) (by decide)
  · exact (hE.dstk (by omega_using [h₂])).symm
  · exact (hE.dsig (o := i * p.n) (l := p.n) (by omega_using [hlen]) (by rw [oSigTmp_eq]; omega_using [h₂])).symm

/-- Another chain of the signature is apart from `AZ`. -/
theorem sig_AZ (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {i i' : Nat} (hi : i < p.len)
    (hi' : i' < p.len) (hne : i' ≠ i) :
    ∀ r ∈ AZ p stk4 σ S sig i, Region.Disjoint ⟨sig + BitVec.ofNat 64 (i' * p.n), p.n⟩ r := by
  have hn := hz.n32
  have hfit := hE.sig_fit
  intro r hr
  simp only [AZ, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨k, hk, rfl⟩ | rfl | rfl | rfl | rfl | rfl
  · exact hE.dsig (chain_le hi') (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk, hn])
  · have h := hE.sig_scr (a := 0) (m := 1600) (by rw [oSigTmp_eq]; decide)
    rw [show at' S 0 = S by simp [at']] at h
    exact h.sub_left (Offset.sub_base sig (chain_le hi'))
  · exact hE.dsig (chain_le hi') (by rw [oSigTmp_eq]; decide)
  · exact hE.dsig (chain_le hi') (by rw [oSigTmp_eq, oKeccak_eq])
  · exact (hE.dstk_sig.sub_right (Offset.sub_base sig (chain_le hi'))).symm
  · have hc : i' * p.n + p.n ≤ i * p.n ∨ i * p.n + p.n ≤ i' * p.n := by
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · left; have := Nat.mul_le_mul_right p.n (show i' + 1 ≤ i by omega_using [h])
        rwa [Nat.add_mul, Nat.one_mul] at this
      · right; have := Nat.mul_le_mul_right p.n (show i + 1 ≤ i' by omega_using [h])
        rwa [Nat.add_mul, Nat.one_mul] at this
    exact Offset.disjoint sig hc (by omega_using [chain_le hi', hfit]) (by omega_using [chain_le hi, hfit])

/-- `thash4` on `A` leaves the addresses of the lanes. -/
theorem t4_fields (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p)
    {m m' : Mem} (hf : Frame (t4ch p.n S 3296 128 (σ.gpr .esp - 16) stk4) m m') {k o : Nat} (hk : k < 4) (h₁ : 16 ≤ o)
    (h₂ : o ≤ 28) : la p m' S k o 4 = la p m S k o 4 := by
  have hn := hz.n32
  refine Proof.MlKem.bytesAt_frame hf (fun r hr => ?_) (by decide)
  simp only [t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl | rfl | rfl
  · refine Entry.dscr (a := Layout.laneA k + p.n + o) (n := 4) (b := 3296 + j * 128 + p.n + 32) (m := p.n) ?_
      (by rw [laneA_eq]; omega_using [hk, hn, h₂]) (by omega_using [hj, hn])
    rw [laneA_eq]
    rcases Nat.lt_or_ge j k with h | h
    · right; omega_using [h, h₁, hn]
    · rcases Nat.lt_or_ge k j with h' | h'
      · left; omega_using [h', h₂, hn]
      · left; have : j = k := by omega_using [h, h']
        subst this; omega_using [h₂]
  · exact Entry.dscr (Or.inr (by rw [laneA_eq]; omega_using [])) (by rw [laneA_eq]; omega_using [hk, hn, h₂]) (by decide)
  · exact Entry.dscr (Or.inr (by rw [laneA_eq]; omega_using [])) (by rw [laneA_eq]; omega_using [hk, hn, h₂]) (by decide)
  · exact Entry.dscr (Or.inl (by rw [laneA_eq, oKeccak_eq]; omega_using [hk, hn, h₂])) (by rw [laneA_eq]; omega_using [hk, hn, h₂])
      (by decide)
  · exact (hE.dstk (by rw [laneA_eq]; omega_using [hk, hn, h₂])).symm

/-- The signature's chains are apart from the lanes of `A`. -/
theorem sig_lanes (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {m m' : Mem} {i : Nat}
    (hi : i < p.len) (hf : Frame ((List.range 4).map (laneR p S)) m m') : sigC p m' sig i = sigC p m sig i := by
  have hn := hz.n32
  refine Proof.MlKem.bytesAt_frame hf (fun r hr => ?_) (by omega_using [hn])
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
  exact hE.dsig (chain_le hi) (by rw [laneA_eq, oSigTmp_eq]; have := List.mem_range.mp hk; omega_using [this, hn])

/-- The signature's chains are apart from what `thash4` changes. -/
theorem sig_t4 (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {o st : Nat} (hlo : Lanes o st)
    {m m' : Mem} {i : Nat} (hi : i < p.len)
    (hf : Frame (t4ch p.n S o st (σ.gpr .esp - 16) stk4) m m') : sigC p m' sig i = sigC p m sig i := by
  have hn := hz.n32
  have hl := chain_le hi
  refine Proof.MlKem.bytesAt_frame hf (fun r hr => ?_) (by omega_using [hn])
  simp only [t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl | rfl | rfl
  · exact hE.dsig hl (by rw [oSigTmp_eq]; rcases hlo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega_using [hj, hn])
  · exact hE.dsig hl (by rw [oSigTmp_eq]; decide)
  · exact hE.dsig hl (by rw [oSigTmp_eq]; decide)
  · exact hE.dsig hl (by rw [oSigTmp_eq, oKeccak_eq])
  · exact (hE.dstk_sig.sub_right (Offset.sub_base sig hl)).symm

/-! ## The chain ends in `B` -/

/-- Chain `i` of lane `k`'s message in `B`. -/
abbrev bm (p : Params) (m : Mem) (S : Addr) (k i : Nat) : List Byte :=
  bytesAt m (at' S (Layout.laneB k + p.n + 32 + i * p.n)) p.n

theorem bm_fit (hz : Sz p) {k i : Nat} (hi : i < p.len) :
    Layout.laneB k + p.n + 32 + i * p.n + p.n ≤ Layout.laneB k + Layout.strideB := by
  have hl := chain_le hi
  rw [hz.len] at hl
  rw [strideB_eq]
  rcases hz.nv with e | e <;> (rw [e] at hl ⊢; omega_using [hl])

/-- Where chain `i` of lane `k` goes in `B`. -/
abbrev bR (p : Params) (S : Addr) (k i : Nat) : Region := ⟨at' S (Layout.laneB k + p.n + 32 + i * p.n), p.n⟩

theorem bR_wch (hz : Sz p) {k i : Nat} (hk : k < 4) (hi : i < p.len) (stk4 : Nat) (σ : State) (S sig : Addr) (kp : Nat) :
    ∃ R ∈ wch p stk4 σ S sig kp, Region.Sub (bR p S k i) R := by
  refine ⟨_, tailB_mem k hk stk4 σ S sig kp, ?_⟩
  have hf := bm_fit hz (k := k) hi
  rw [laneB_eq, strideB_eq] at hf
  have e := sub_tailB (p := p) (S := S) (k := k) (a := p.n + 32 + i * p.n) (l := p.n) (by omega_using [])
    (by rw [strideB_eq]; omega_using [hf])
  rwa [show Layout.laneB k + (p.n + 32 + i * p.n) = Layout.laneB k + p.n + 32 + i * p.n by omega_using []] at e

/-- Two places of chain ends in `B`. -/
theorem bR_disj (hz : Sz p) {k i k' i' : Nat} (hk : k < 4) (hi : i < p.len) (hk' : k' < 4) (hi' : i' < p.len)
    (h : k ≠ k' ∨ i ≠ i') (S : Addr) : Region.Disjoint (bR p S k i) (bR p S k' i') := by
  have hf := bm_fit hz (k := k) hi
  rw [laneB_eq, strideB_eq] at hf
  have hf' := bm_fit hz (k := k') hi'
  rw [laneB_eq, strideB_eq] at hf'
  have hc : Layout.laneB k + p.n + 32 + i * p.n + p.n ≤ Layout.laneB k' + p.n + 32 + i' * p.n ∨
      Layout.laneB k' + p.n + 32 + i' * p.n + p.n ≤ Layout.laneB k + p.n + 32 + i * p.n := by
    rw [laneB_eq, laneB_eq]
    rcases h with h | h
    · rcases Nat.lt_or_gt_of_ne h with h | h <;> omega_using [h, hf, hf']
    · rcases Nat.lt_or_gt_of_ne h with h | h
      · by_cases e : k = k'
        · subst e; left
          have := Nat.mul_le_mul_right p.n (show i + 1 ≤ i' by omega_using [h]); rw [Nat.add_mul, Nat.one_mul] at this
          omega_using [this]
        · rcases Nat.lt_or_gt_of_ne e with e | e <;> omega_using [e, hf, hf']
      · by_cases e : k = k'
        · subst e; right
          have := Nat.mul_le_mul_right p.n (show i' + 1 ≤ i by omega_using [h]); rw [Nat.add_mul, Nat.one_mul] at this
          omega_using [this]
        · rcases Nat.lt_or_gt_of_ne e with e | e <;> omega_using [e, hf, hf']
  exact Entry.dscr hc (by rw [laneB_eq]; omega_using [hf, hk])
    (by rw [laneB_eq]; omega_using [hf', hk'])

/-- A place of a chain end in `B` and a range of a lane of `A`. -/
theorem bR_la (hz : Sz p) {k i k' o l : Nat} (hk : k < 4) (hi : i < p.len) (hk' : k' < 4) (ho : o + l ≤ p.n + 32)
    (S : Addr) : Region.Disjoint (bR p S k i) ⟨at' S (Layout.laneA k' + p.n + o), l⟩ := by
  have hn := hz.n32
  have hf := bm_fit hz (k := k) hi
  rw [laneB_eq, strideB_eq] at hf
  exact Entry.dscr (Or.inr (by rw [laneA_eq, laneB_eq]; omega_using [hk', ho, hn]))
    (by rw [laneB_eq]; omega_using [hf, hk]) (by rw [laneA_eq]; omega_using [hk', ho, hn])

/-- A chain end in `B` and a fields' range of a lane of `B`. -/
theorem bR_fB (hz : Sz p) {k i k' o : Nat} (hk : k < 4) (hi : i < p.len) (hk' : k' < 4) (ho₁ : 16 ≤ o)
    (ho : o + 4 ≤ 32) (S : Addr) : Region.Disjoint (bR p S k i) ⟨at' S (Layout.laneB k' + p.n + o), 4⟩ := by
  have hn := hz.n32
  have hf := bm_fit hz (k := k) hi
  rw [laneB_eq, strideB_eq] at hf
  have hc : Layout.laneB k' + p.n + o + 4 ≤ Layout.laneB k + p.n + 32 + i * p.n ∨
      Layout.laneB k + p.n + 32 + i * p.n + p.n ≤ Layout.laneB k' + p.n + o := by
    rw [laneB_eq, laneB_eq]
    by_cases e : k = k'
    · subst e; left; omega_using [ho]
    · rcases Nat.lt_or_gt_of_ne e with e | e <;> omega_using [e, hf, ho, ho₁]
  exact Entry.dscr hc.symm (by rw [laneB_eq]; omega_using [hf, hk])
    (by rw [laneB_eq]; omega_using [hk', ho, hn])

/-- A chain end in `B` and a chain of the signature. -/
theorem bR_sig (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {k i i' : Nat} (hk : k < 4)
    (hi : i < p.len) (hi' : i' < p.len) : Region.Disjoint (bR p S k i) ⟨sig + BitVec.ofNat 64 (i' * p.n), p.n⟩ := by
  have hf := bm_fit hz (k := k) hi
  rw [laneB_eq, strideB_eq] at hf
  exact (hE.dsig (chain_le hi') (by rw [oSigTmp_eq, laneB_eq]; omega_using [hf, hk])).symm

/-! ## The invariants -/

/-- Before chain `i`: the lanes' fields, the ends of the chains before it in
`B`, the signature's chains before it captured. -/
structure ChainInv (p : Params) (stk4 : Nat) (σ : State) (S sig : Addr) (kp idx : Nat) (pkSeed a16 skSeed : List Byte)
    (i : Nat) (t : State) : Prop where
  base : Base p stk4 σ S sig kp t
  esi : t.gpr .esi = BitVec.ofNat 32 i
  lanes : ∀ k < 4, LaneSet p t.mem S kp k
  ends : ∀ k < 4, ∀ i' < i, bm p t.mem S k i' = cv p skSeed pkSeed a16 kp k i' 15
  sigs : ∀ i' < p.len, sigC p t.mem sig i' = if InR kp idx ∧ i' < i then
    wotsChainAt p skSeed pkSeed a16 idx i' (digitAt σ.mem S i') else sigC p σ.mem sig i'

/-- Before step `j` of chain `i`, from the memory `m₀` at the chain's start. -/
structure StepInv (p : Params) (stk4 : Nat) (σ : State) (S sig : Addr) (kp idx : Nat) (pkSeed a16 skSeed : List Byte)
    (m₀ : Mem) (i j : Nat) (t : State) : Prop where
  base : Base p stk4 σ S sig kp t
  esi : t.gpr .esi = BitVec.ofNat 32 i
  edi : t.gpr .edi = BitVec.ofNat 32 j
  lanes : ∀ k < 4, ∃ h, LaneA p t.mem S k WOTS_HASH (kp + k) i h (cv p skSeed pkSeed a16 kp k i j)
  fr : Frame (AZ p stk4 σ S sig i) m₀ t.mem
  sigc : sigC p t.mem sig i = if InR kp idx ∧ digitAt σ.mem S i < j then
    wotsChainAt p skSeed pkSeed a16 idx i (digitAt σ.mem S i) else sigC p m₀ sig i

/-- Before step `j` of chain `i`. -/
def StepI (p : Params) (stk4 : Nat) (σ : State) (S sig : Addr) (kp idx : Nat) (pkSeed a16 skSeed : List Byte)
    (i j : Nat) (t : State) : Prop :=
  ∃ t₀, ChainInv p stk4 σ S sig kp idx pkSeed a16 skSeed i t₀ ∧
    StepInv p stk4 σ S sig kp idx pkSeed a16 skSeed t₀.mem i j t

/-- After the private key values' addresses and messages. -/
def PrfPost (p : Params) (stk4 : Nat) (σ : State) (S sig : Addr) (kp idx : Nat) (pkSeed a16 skSeed : List Byte)
    (i : Nat) (t : State) : Prop :=
  ∃ t₀, ChainInv p stk4 σ S sig kp idx pkSeed a16 skSeed i t₀ ∧ Base p stk4 σ S sig kp t ∧
    t.gpr .esi = BitVec.ofNat 32 i ∧ (∀ k < 4, LaneA p t.mem S k WOTS_PRF (kp + k) i 0 skSeed) ∧
    Frame ((List.range 4).map (laneR p S)) t₀.mem t.mem

/-- After `PRF`: the private key values. -/
def HeadMid (p : Params) (stk4 : Nat) (σ : State) (S sig : Addr) (kp idx : Nat) (pkSeed a16 skSeed : List Byte)
    (i : Nat) (t : State) : Prop :=
  ∃ t₀, ChainInv p stk4 σ S sig kp idx pkSeed a16 skSeed i t₀ ∧ Base p stk4 σ S sig kp t ∧
    t.gpr .esi = BitVec.ofNat 32 i ∧
    (∀ k < 4, LaneA p t.mem S k WOTS_PRF (kp + k) i 0 (cv p skSeed pkSeed a16 kp k i 0)) ∧
    Frame (AZ p stk4 σ S sig i) t₀.mem t.mem ∧ sigC p t.mem sig i = sigC p t₀.mem sig i

/-- After step `j`'s capture and hash addresses, the lanes' messages are
the values after `j` steps (`d = j`), and after its `F`, after `j + 1`
(`d = j + 1`). -/
def StepAt (p : Params) (stk4 : Nat) (σ : State) (S sig : Addr) (kp idx : Nat) (pkSeed a16 skSeed : List Byte)
    (i j d : Nat) (t : State) : Prop :=
  ∃ t₀, ChainInv p stk4 σ S sig kp idx pkSeed a16 skSeed i t₀ ∧ Base p stk4 σ S sig kp t ∧
    t.gpr .esi = BitVec.ofNat 32 i ∧ t.gpr .edi = BitVec.ofNat 32 j ∧
    (∀ k < 4, LaneA p t.mem S k WOTS_HASH (kp + k) i j (cv p skSeed pkSeed a16 kp k i d)) ∧
    Frame (AZ p stk4 σ S sig i) t₀.mem t.mem ∧
    sigC p t.mem sig i = if InR kp idx ∧ digitAt σ.mem S i < j + 1 then
      wotsChainAt p skSeed pkSeed a16 idx i (digitAt σ.mem S i) else sigC p t₀.mem sig i

/-! ## The private key values -/

theorem prfs_ok (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {i : Nat} (hi : i < p.len)
    {t₀ : State} (h : ChainInv p stk4 σ S sig kp idx pkSeed a16 skSeed i t₀) :
    WP isa (.block (Wots.prfLanes (L p))) t₀ (PrfPost p stk4 σ S sig kp idx pkSeed a16 skSeed i) := by
  have hn := hz.n32
  have hi32 : i < 2 ^ 32 := by have := hz.len67; omega_using [hi, this]
  have hlR : ∀ {k : Nat}, k < 4 → laneR p S k ∈ (List.range 4).map (laneR p S) := fun hk =>
    List.mem_map.mpr ⟨_, List.mem_range.mpr hk, rfl⟩
  refine WP.mono (wp_range_flatMap 4 (P := fun j t => Base p stk4 σ S sig kp t ∧
      (∀ g, g ≠ .eax → t.gpr g = t₀.gpr g) ∧
      (∀ k < 4, la p t.mem S k 20 4 = toByte (kp + k) 4) ∧
      (∀ k < j, LaneA p t.mem S k WOTS_PRF (kp + k) i 0 skSeed) ∧
      Frame ((List.range 4).map (laneR p S)) t₀.mem t.mem)
    ⟨h.base, fun _ _ => rfl, fun k hk => (h.lanes k hk).a20, fun _ h => absurd h (by omega_using []), Frame.refl _ _⟩
    fun j hj t ht => ?_) fun t₁ ht₁ =>
      ⟨t₀, h, ht₁.1, by rw [ht₁.2.1 _ (by decide), h.esi], ht₁.2.2.2.1, ht₁.2.2.2.2⟩
  refine WP.mono (prfLane_ok hE hz hj hi32 ht.1 (by rw [ht.2.1 _ (by decide), h.esi])) fun t' h' => ?_
  obtain ⟨b', g', y16, y24, y28, ym, y20, f'⟩ := h'
  refine ⟨b', fun g hg => by rw [g' g hg, ht.2.1 g hg], fun k hk => ?_, fun k hk => ?_,
    ht.2.2.2.2.trans (f'.mono fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hlR hj)⟩
  · by_cases e : k = j
    · subst e; rw [y20, ht.2.2.1 k hk]
    · rw [la_keep hz (o₁ := 16) (f'.sub fun r hr => ⟨_, hr, fun _ h => h⟩) hj hk (by omega_using [])
        (by omega_using []) (by omega_using []) (by omega_using [hn]) (Or.inl (Ne.symm e)), ht.2.2.1 k hk]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
    · exact (ht.2.2.2.1 k hk').keep hz f' hj (by omega_using [hk', hj]) (by omega_using [hk'])
    · exact ⟨y16, by rw [y20, ht.2.2.1 _ hj], y24, y28, ym⟩

/-- `PRF` of the private key values' messages. -/
theorem prfCall (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {i : Nat} (hi : i < p.len)
    {t t' : State} (h : PrfPost p stk4 σ S sig kp idx pkSeed a16 skSeed i t)
    (tp : TPost (famOf p) p.n Layout.oA Layout.strideA (2 * (L p).n + 32) stk4 t t') :
    HeadMid p stk4 σ S sig kp idx pkSeed a16 skSeed i t' := by
  have hkp := hE.kp_lt hz
  have h16 := a16_length hE.env
  obtain ⟨t₀, hc, hb, hsi, hl, hf⟩ := h
  obtain ⟨hb', hcs, hout, hf'⟩ := hb.tpost hE hz (Or.inl ⟨rfl, rfl⟩) tp
  refine ⟨t₀, hc, hb', by rw [hcs _ (by simp [calleeSaved]), hsi], fun k hk => ?_,
    (frame_AZ hf sub_AZ_lanes).trans (frame_AZ hf' (sub_AZ_t4 hz)),
    by rw [sig_t4 hE hz (Or.inl ⟨rfl, rfl⟩) hi hf', sig_lanes hE hz hi hf]⟩
  have l := hl k hk
  refine ⟨by rw [t4_fields hE hz hf' hk (by decide) (by decide)]; exact l.f16,
    by rw [t4_fields hE hz hf' hk (by decide) (by decide)]; exact l.f20,
    by rw [t4_fields hE hz hf' hk (by decide) (by decide)]; exact l.f24,
    by rw [t4_fields hE hz hf' hk (by decide) (by decide)]; exact l.f28, ?_⟩
  have e := hout k hk
  rw [show 3296 + k * 128 = Layout.laneA k by rw [laneA_eq]; omega_using [],
    show 2 * (L p).n + 32 = 2 * p.n + 32 from rfl, laneA_msg (hb.env hE hz) hk l] at e
  show la p t'.mem S k 32 p.n = _
  rw [cv, chainAt_zero hz h16 (pk_length hE.env) (by omega_using [hkp, hk])]
  exact e

/-- The type `WOTS_HASH`, and `j ← 0`. -/
theorem hashType_ok (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {i : Nat} (hi : i < p.len)
    {t₂ : State} (h : HeadMid p stk4 σ S sig kp idx pkSeed a16 skSeed i t₂) :
    WP isa (.block (Wots.hashType (L p))) t₂ (StepI p stk4 σ S sig kp idx pkSeed a16 skSeed i 0) := by
  have hn := hz.n32
  obtain ⟨t₀, hc, hb₂, hsi₂, hl₂, hf₂, hsg₂⟩ := h
  have hlR : ∀ {k : Nat}, k < 4 → laneR p S k ∈ (List.range 4).map (laneR p S) := fun hk =>
    List.mem_map.mpr ⟨_, List.mem_range.mpr hk, rfl⟩
  simp only [Wots.hashType]
  refine WP.block_append (WP.mono (wp_range_flatMap 4 (P := fun j t => Base p stk4 σ S sig kp t ∧
      (∀ g, g ≠ .eax → t.gpr g = t₂.gpr g) ∧
      (∀ k < 4, (k < j → LaneA p t.mem S k WOTS_HASH (kp + k) i 0 (cv p skSeed pkSeed a16 kp k i 0)) ∧
        (j ≤ k → LaneA p t.mem S k WOTS_PRF (kp + k) i 0 (cv p skSeed pkSeed a16 kp k i 0))) ∧
      Frame ((List.range 4).map (laneR p S)) t₂.mem t.mem)
    ⟨hb₂, fun _ _ => rfl, fun k hk => ⟨fun h => absurd h (by omega_using []), fun _ => hl₂ k hk⟩, Frame.refl _ _⟩
    fun j hj t ht => ?_) fun t₃ ht₃ => ?_)
  · simp only [Layout.adrsOff]
    rw [← List.append_nil (setField .ebx (Layout.laneA j + p.n + 16) 0)]
    refine setField_base hE ht.1 (tailA_of hz hj (by decide) (by decide)) (by decide) fun t' b' g' y' f' => ?_
    refine WP.block_nil ⟨b', fun g hg => by rw [g' g hg, ht.2.1 g hg], fun k hk => ⟨fun hk' => ?_, fun hk' => ?_⟩,
      ht.2.2.2.trans (f'.sub fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, hlR hj, la_sub (by omega_using []) (by omega_using [hn])⟩)⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with h' | rfl
      · exact ((ht.2.2.1 k hk).1 h').keep' hz f' hj hk (by omega_using [h']) (by omega_using []) (by omega_using [hn])
      · exact ((ht.2.2.1 k hk).2 (Nat.le_refl _)).set16 hz hk f' y'
    · exact ((ht.2.2.1 k hk).2 (by omega_using [hk'])).keep' hz f' hj hk (by omega_using [hk']) (by omega_using [])
        (by omega_using [hn])
  refine wp_movi fun t₄ u₄ => WP.block_nil ?_
  obtain ⟨hb₃, hg₃, hl₃, hf₃⟩ := ht₃
  have hm : t₄.mem = t₃.mem := u₄.mem
  refine ⟨t₀, hc, hb₃.regs u₄.mem u₄.rd u₄.wr (u₄.other _ (by decide)) (u₄.other _ (by decide)),
    by rw [u₄.other _ (by decide), hg₃ _ (by decide), hsi₂], by rw [u₄.gpr]; rfl,
    fun k hk => ⟨0, by rw [hm]; exact (hl₃ k hk).1 hk⟩,
    by rw [hm]; exact hf₂.trans (frame_AZ hf₃ sub_AZ_lanes), ?_⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => absurd h.2 (by omega_using []))), hm,
    sig_lanes hE hz hi hf₃, hsg₂]

end VG.Proof.SlhDsa.X86.Wots4

/-! ## The steps and the ends of a chain

A step of the chains: its capture and hash addresses (`stepPre_ok`), its
`F` (`stepCall`), and its counter (`stepEnd_ok`); the chain ends to the
lanes of `B` (`toB_ok`), and the end of a chain (`chainEnd_ok`); and the
invariant before the first chain, from the setup (`chain0`).
-/

namespace VG.Proof.SlhDsa.X86.Wots4

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86
open VG.Proof.MlKem.X86 (P0 E0 frameR P0_esp P0_wr)
open VG.Proof.SlhDsa (fld)

variable {p : Params} {stk4 : Nat} {σ : State} {S sig : Addr} {kp idx : Nat} {pkSeed a16 skSeed : List Byte}

theorem sig_step (P : Prop) [Decidable P] {d j : Nat} (f : Nat → List Byte) (Y : List Byte) :
    (if P ∧ j = d then f j else if P ∧ d < j then f d else Y) = if P ∧ d < j + 1 then f d else Y := by
  by_cases hP : P
  · by_cases h₁ : j = d
    · subst h₁; simp [hP]
    · by_cases h₂ : d < j
      · simp [hP, h₁, h₂, show d < j + 1 by omega_using [h₂]]
      · simp [hP, h₁, h₂, show ¬ d < j + 1 by omega_using [h₁, h₂]]
  · simp [hP]

theorem zf_ne {s : State} {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hab : a ≤ b)
    (h : s.zf = some (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0)) : isa.eval .ne s = some (decide (a < b)) := by
  show s.zf.map (!·) = _
  rw [h, sub_beq ha hb]
  by_cases e : a = b
  · subst e; simp
  · simp [e, show a < b by omega_using [hab, e]]

/-! ## A step -/

/-- A step's capture and hash addresses `j`. -/
theorem stepPre_ok (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {i j : Nat}
    (hi : i < p.len) (hj : j < 15) {t : State} (h : StepI p stk4 σ S sig kp idx pkSeed a16 skSeed i j t) :
    WP isa (.block (Wots.capture (L p) ++ Wots.hashAdrs (L p))) t
      (StepAt p stk4 σ S sig kp idx pkSeed a16 skSeed i j j) := by
  have hn := hz.n32
  obtain ⟨t₀, hc, hs⟩ := h
  have hlR : ∀ {k : Nat}, k < 4 → laneR p S k ∈ (List.range 4).map (laneR p S) := fun hk =>
    List.mem_map.mpr ⟨_, List.mem_range.mpr hk, rfl⟩
  refine WP.block_append (WP.mono (capture_ok hE hz hi (by omega_using [hj]) hs.base hs.esi hs.edi fun k hk => by
      obtain ⟨_, l⟩ := hs.lanes k hk; exact l.msg) fun t₁ ⟨hb₁, hg₁, hs₁, hf₁⟩ => ?_)
  have hl₁ : ∀ k < 4, ∃ h', LaneA p t₁.mem S k WOTS_HASH (kp + k) i h' (cv p skSeed pkSeed a16 kp k i j) := by
    intro k hk
    obtain ⟨h', l⟩ := hs.lanes k hk
    have e : ∀ o l, 16 ≤ o → o + l ≤ p.n + 32 → la p t₁.mem S k o l = la p t.mem S k o l := fun o l h₁ h₂ =>
      Proof.MlKem.bytesAt_frame hf₁ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (hE.dsig (o := i * p.n) (l := p.n) (by omega_using [chain_le hi])
          (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk, hn, h₂])).symm) (by omega_using [h₂, hn])
    exact ⟨h', by rw [e 16 4 (by decide) (by omega_using [hn])]; exact l.f16,
      by rw [e 20 4 (by decide) (by omega_using [hn])]; exact l.f20, by rw [e 24 4 (by decide) (by omega_using [hn])]; exact l.f24,
      by rw [e 28 4 (by decide) (by omega_using [hn])]; exact l.f28, by rw [e 32 p.n (by decide) (by omega_using [])]; exact l.msg⟩
  have hdi₁ : t₁.gpr .edi = BitVec.ofNat 32 j := by rw [hg₁ _ (by decide) (by decide) (by decide) (by decide), hs.edi]
  have hjv : (t₁.gpr .edi).toNat = j := by rw [hdi₁, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hj])]
  simp only [Wots.hashAdrs]
  refine WP.mono (wp_range_flatMap 4 (P := fun j' u => Base p stk4 σ S sig kp u ∧ (∀ g, g ≠ .eax → u.gpr g = t₁.gpr g) ∧
      (∀ k < 4, (k < j' → LaneA p u.mem S k WOTS_HASH (kp + k) i j (cv p skSeed pkSeed a16 kp k i j)) ∧
        (j' ≤ k → ∃ h', LaneA p u.mem S k WOTS_HASH (kp + k) i h' (cv p skSeed pkSeed a16 kp k i j))) ∧
      Frame ((List.range 4).map (laneR p S)) t₁.mem u.mem)
    ⟨hb₁, fun _ _ => rfl, fun k hk => ⟨fun h' => absurd h' (by omega_using []), fun _ => hl₁ k hk⟩, Frame.refl _ _⟩
    fun j' hj' u hu => ?_) fun t₂ ht₂ => ?_
  · simp only [Layout.adrsOff]
    rw [← List.append_nil (setFieldR .ebx (Layout.laneA j' + p.n + 28) .edi)]
    refine setFieldR_base hE hu.1 (tailA_of hz hj' (by decide) (by decide)) fun u' b' g' y' f' => ?_
    rw [hu.2.1 _ (by decide), hjv] at y'
    refine WP.block_nil ⟨b', fun g hg => by rw [g' g hg, hu.2.1 g hg], fun k hk => ⟨fun hk' => ?_, fun hk' => ?_⟩,
      hu.2.2.2.trans (f'.sub fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, hlR hj', la_sub (by omega_using []) (by omega_using [hn])⟩)⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with h' | rfl
      · exact ((hu.2.2.1 k hk).1 h').keep' hz f' hj' hk (by omega_using [h']) (by omega_using []) (by omega_using [hn])
      · obtain ⟨_, l⟩ := (hu.2.2.1 k hk).2 (Nat.le_refl _)
        exact l.set28 hz hk f' y'
    · obtain ⟨h', l⟩ := (hu.2.2.1 k hk).2 (by omega_using [hk'])
      exact ⟨h', l.keep' hz f' hj' hk (by omega_using [hk']) (by omega_using []) (by omega_using [hn])⟩
  obtain ⟨hb₂, hg₂, hl₂, hf₂⟩ := ht₂
  refine ⟨t₀, hc, hb₂, by rw [hg₂ _ (by decide), hg₁ _ (by decide) (by decide) (by decide) (by decide), hs.esi],
    by rw [hg₂ _ (by decide), hdi₁], fun k hk => (hl₂ k hk).1 hk,
    (hs.fr.trans (frame_AZ hf₁ sub_AZ_sig)).trans (frame_AZ hf₂ sub_AZ_lanes), ?_⟩
  rw [sig_lanes hE hz hi hf₂, hs₁, hs.sigc]
  exact sig_step _ (fun x => wotsChainAt p skSeed pkSeed a16 idx i x) _

/-- A step's `F`. -/
theorem stepCall (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {i j : Nat} (hi : i < p.len)
    {t t' : State} (h : StepAt p stk4 σ S sig kp idx pkSeed a16 skSeed i j j t)
    (tp : TPost (famOf p) p.n Layout.oA Layout.strideA (2 * (L p).n + 32) stk4 t t') :
    StepAt p stk4 σ S sig kp idx pkSeed a16 skSeed i j (j + 1) t' := by
  have h16 := a16_length hE.env
  obtain ⟨t₀, hc, hb, hsi, hdi, hl, hf, hsg⟩ := h
  obtain ⟨hb', hcs, hout, hf'⟩ := hb.tpost hE hz (Or.inl ⟨rfl, rfl⟩) tp
  refine ⟨t₀, hc, hb', by rw [hcs _ (by simp [calleeSaved]), hsi], by rw [hcs _ (by simp [calleeSaved]), hdi],
    fun k hk => ?_, hf.trans (frame_AZ hf' (sub_AZ_t4 hz)), by rw [sig_t4 hE hz (Or.inl ⟨rfl, rfl⟩) hi hf', hsg]⟩
  have l := hl k hk
  refine ⟨by rw [t4_fields hE hz hf' hk (by decide) (by decide)]; exact l.f16,
    by rw [t4_fields hE hz hf' hk (by decide) (by decide)]; exact l.f20,
    by rw [t4_fields hE hz hf' hk (by decide) (by decide)]; exact l.f24,
    by rw [t4_fields hE hz hf' hk (by decide) (by decide)]; exact l.f28, ?_⟩
  have e := hout k hk
  rw [show 3296 + k * 128 = Layout.laneA k by rw [laneA_eq]; omega_using [],
    show 2 * (L p).n + 32 = 2 * p.n + 32 from rfl, laneA_msg (hb.env hE hz) hk l] at e
  show la p t'.mem S k 32 p.n = _
  rw [cv, chainAt_succ hz h16 (pk_length hE.env)]
  exact e

/-- A step's counter, `j + 1`, and its comparison with 15. -/
theorem stepEnd_ok {i j : Nat} (hj : j < 15) {t : State} (h : StepAt p stk4 σ S sig kp idx pkSeed a16 skSeed i j (j + 1) t) :
    WP isa (.block [.alu .add .edi (.imm 1), .alu .cmp .edi (.imm 15)]) t (fun t' =>
      StepI p stk4 σ S sig kp idx pkSeed a16 skSeed i (j + 1) t' ∧ isa.eval .ne t' = some (decide (j + 1 < 15))) := by
  obtain ⟨t₀, hc, hb, hsi, hdi, hl, hf, hsg⟩ := h
  refine wp_addi fun t₁ u₁ => wp_cmpi fun t₂ f₂ _ zf₂ => WP.block_nil ?_
  have hdi₁ : t₁.gpr .edi = BitVec.ofNat 32 (j + 1) := by
    rw [u₁.gpr, hdi, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add]
  have hm : t₂.mem = t.mem := by rw [f₂.mem, u₁.mem]
  have hb₂ : Base p stk4 σ S sig kp t₂ := hb.regs hm (by rw [f₂.rd, u₁.rd]) (by rw [f₂.wr, u₁.wr])
    (by rw [f₂.gpr, u₁.other _ (by decide)]) (by rw [f₂.gpr, u₁.other _ (by decide)])
  refine ⟨⟨t₀, hc, ⟨hb₂, by rw [f₂.gpr, u₁.other _ (by decide), hsi], by rw [f₂.gpr, hdi₁],
    fun k hk => ⟨j, by rw [hm]; exact hl k hk⟩, by rw [hm]; exact hf, by rw [hm]; exact hsg⟩⟩, ?_⟩
  rw [hdi₁] at zf₂
  exact zf_ne (by omega_using [hj]) (by decide) (by omega_using [hj]) zf₂

/-! ## The ends of the chains to `B` -/

/-- `toB`: the end of chain `i` of each lane to its message in `B`. -/
theorem toB_ok (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {i : Nat} (hi : i < p.len) {t : State}
    (hb : Base p stk4 σ S sig kp t) (hsi : t.gpr .esi = BitVec.ofNat 32 i) {is : List Instr} {Q : State → Prop}
    (kk : ∀ t', Base p stk4 σ S sig kp t' → (∀ g, g ≠ .eax → g ≠ .edx → t'.gpr g = t.gpr g) →
      (∀ k < 4, bytesAt t'.mem (at' S (Layout.laneB k + p.n + 32 + i * p.n)) p.n = la p t.mem S k 32 p.n) →
      Frame ((List.range 4).map fun k => bR p S k i) t.mem t'.mem → WP isa (.block is) t' Q) :
    WP isa (.block (Wots.toB (L p) ++ is)) t Q := by
  have hn := hz.n32
  have h4 := hz.n4
  simp only [Wots.toB, List.append_assoc, List.cons_append, List.nil_append]
  refine wp_mov fun t₁ u₁ => mulN_ok (n := p.n) (x := i) (by rw [u₁.gpr, hsi]) fun t₂ u₂ => ?_
  refine wp_add fun t₃ u₃ _ => ?_
  have hm₃ : t₃.mem = t.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  have hg₃ : ∀ g, g ≠ .edx → t₃.gpr g = t.gpr g := fun g h₂ => by
    rw [u₃.other _ h₂, u₂.other _ h₂, u₁.other _ h₂]
  have hb₃ : Base p stk4 σ S sig kp t₃ := hb.regs hm₃ (by rw [u₃.rd, u₂.rd, u₁.rd]) (by rw [u₃.wr, u₂.wr, u₁.wr])
    (hg₃ _ (by decide)) (hg₃ _ (by decide))
  have hdx : t₃.gpr .edx = BitVec.ofNat 32 (i * p.n) + σ.gpr .ebx := by
    rw [u₃.gpr, u₂.gpr, u₂.other _ (by decide), u₁.other _ (by decide), hb.ebx]
  refine WP.block_append (WP.mono (wp_range_flatMap 4 (P := fun K u => Base p stk4 σ S sig kp u ∧
      (∀ g, g ≠ .eax → u.gpr g = t₃.gpr g) ∧
      (∀ k < K, bytesAt u.mem (at' S (Layout.laneB k + p.n + 32 + i * p.n)) p.n = la p t.mem S k 32 p.n) ∧
      Frame ((List.range K).map fun k => bR p S k i) t₃.mem u.mem)
    ⟨hb₃, fun _ _ => rfl, fun _ h => absurd h (by omega_using []), by simpa using Frame.refl [] t₃.mem⟩
    fun K hK u hu => ?_) fun u hu => ?_)
  · have hdxu : u.gpr .edx = BitVec.ofNat 32 (i * p.n) + σ.gpr .ebx := by rw [hu.2.1 _ (by decide), hdx]
    have hfit := bm_fit hz (k := K) hi
    rw [laneB_eq, strideB_eq] at hfit
    refine WP.mono (copyWords_ok (s := u) (by decide) (by decide) hdxu hu.1.ebx
      (D := at' S (Layout.laneB K + p.n + 32 + i * p.n)) (A := at' S (Layout.laneA K + p.n + 32))
      (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) ?_ (by omega_using [h4, hn])) fun u' c => ?_
    · rw [BitVec.add_comm, hE.addr_Sk (by simp only [Layout.msgOff]; rw [laneB_eq]; omega_using [hfit, hj, hK, h4]),
        Offset.add_add]
      exact congrArg (fun x => S + BitVec.ofNat 64 x) (by simp only [Layout.msgOff]; omega_using [])
    · rw [hE.addr_S (by simp only [Layout.msgOff]; rw [laneA_eq]; omega_using [hj, hK, h4, hn]), Offset.add_add]
      simp only [Layout.msgOff, Nat.add_assoc]
    · rw [Offset.add_add]; exact hE.inScr hu.1.wr (by rw [laneB_eq]; omega_using [hfit, hj, hK, h4])
    · rw [Offset.add_add]; exact hE.inScr' hu.1.wr (by rw [laneA_eq]; omega_using [hj, hK, h4, hn])
    · rw [h4]; exact bR_la hz hK hi hK (o := 32) (l := p.n) (by omega_using []) S
    rw [h4] at c
    have hf' : Frame [bR p S K i] u.mem u'.mem := c.frame
    refine ⟨hu.1.ofFrame c.rd c.wr (c.gpr _ (by decide)) (c.gpr _ (by decide)) hf'
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact bR_wch hz hK hi stk4 σ S sig kp),
      fun g hg => by rw [c.gpr g hg, hu.2.1 g hg], fun k hk => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
      · rw [Proof.MlKem.bytesAt_frame hf' (fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr
            exact bR_disj hz (by omega_using [hk', hK]) hi hK hi (Or.inl (by omega_using [hk'])) S) (by omega_using [hn]),
          hu.2.2.1 k hk']
      · rw [bytesAt_ext (a := at' S (Layout.laneA k + p.n + 32)) fun q hq => c.bytes q hq]
        have e₂ := Proof.MlKem.bytesAt_frame (p := at' S (Layout.laneA k + p.n + 32)) (len := p.n) hu.2.2.2 (fun r hr => by
          obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hr
          exact (bR_la hz (by have := List.mem_range.mp hk'; omega_using [this, hK]) hi hK (o := 32) (l := p.n)
            (by omega_using []) S).symm)
          (by omega_using [hn])
        rw [e₂, hm₃]
    · rw [List.range_succ, List.map_append, List.map_singleton]
      exact frame_cat hu.2.2.2 hf'
  · exact kk u hu.1 (fun g h₁ h₂ => by rw [hu.2.1 g h₁, hg₃ g h₂]) hu.2.2.1 (by rw [← hm₃]; exact hu.2.2.2)

/-! ## The end of a chain -/

theorem fB_AZ (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {k o i : Nat} (hk : k < 4) (ho : o ≤ 28)
    (hi : i < p.len) : ∀ r ∈ AZ p stk4 σ S sig i, Region.Disjoint ⟨at' S (Layout.laneB k + p.n + o), 4⟩ r := by
  have hn := hz.n32
  exact B_AZ hE hz (a := Layout.laneB k + p.n + o) (l := 4) (by rw [laneB_eq]; omega_using [])
    (by rw [laneB_eq]; omega_using [hn, hk, ho]) hi

theorem bR_AZ (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {k i' i : Nat} (hk : k < 4)
    (hi' : i' < p.len) (hi : i < p.len) : ∀ r ∈ AZ p stk4 σ S sig i, Region.Disjoint (bR p S k i') r := by
  have hf := bm_fit hz (k := k) hi'
  rw [laneB_eq, strideB_eq] at hf
  exact B_AZ hE hz (a := Layout.laneB k + p.n + 32 + i' * p.n) (l := p.n) (by rw [laneB_eq]; omega_using [])
    (by rw [laneB_eq]; omega_using [hf, hk]) hi

/-- A range of `scratch` before the signature's copy and a chain of the signature. -/
theorem scr_sig (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) {i a l : Nat} (hi : i < p.len)
    (ha : a + l ≤ Layout.oSigTmp) : Region.Disjoint ⟨at' S a, l⟩ ⟨sig + BitVec.ofNat 64 (i * p.n), p.n⟩ :=
  (hE.dsig (chain_le hi) ha).symm

theorem LaneSet.frame {m m' : Mem} {k : Nat} {rs : List Region} (hl : LaneSet p m S kp k) (hf : Frame rs m m')
    (hA : ∀ r ∈ rs, Region.Disjoint ⟨at' S (Layout.laneA k + p.n + 20), 4⟩ r)
    (hB : ∀ o, 16 ≤ o → o ≤ 28 → ∀ r ∈ rs, Region.Disjoint ⟨at' S (Layout.laneB k + p.n + o), 4⟩ r) :
    LaneSet p m' S kp k :=
  ⟨(Proof.MlKem.bytesAt_frame hf hA (by decide)).trans hl.a20,
    (Proof.MlKem.bytesAt_frame hf (hB 16 (by decide) (by decide)) (by decide)).trans hl.b16,
    (Proof.MlKem.bytesAt_frame hf (hB 20 (by decide) (by decide)) (by decide)).trans hl.b20,
    (Proof.MlKem.bytesAt_frame hf (hB 24 (by decide) (by decide)) (by decide)).trans hl.b24,
    (Proof.MlKem.bytesAt_frame hf (hB 28 (by decide) (by decide)) (by decide)).trans hl.b28⟩

/-- The last capture, the chain ends to `B`, and `i + 1`, compared with `len`. -/
theorem chainEnd_ok (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {i : Nat} (hi : i < p.len)
    {u : State} (h : StepI p stk4 σ S sig kp idx pkSeed a16 skSeed i 15 u) :
    WP isa (.block (Wots.capture (L p) ++ (Wots.toB (L p) ++
      ([.alu .add .esi (.imm 1), .alu .cmp .esi (.imm (BitVec.ofNat 32 (L p).len))] : List Instr)))) u (fun t' =>
      ChainInv p stk4 σ S sig kp idx pkSeed a16 skSeed (i + 1) t' ∧ isa.eval .ne t' = some (decide (i + 1 < p.len))) := by
  have hn := hz.n32
  have hl67 := hz.len67
  obtain ⟨t₀, h, hu⟩ := h
  refine WP.block_append (WP.mono (capture_ok hE hz hi (by decide) hu.base hu.esi hu.edi fun k hk => by
      obtain ⟨_, l⟩ := hu.lanes k hk; exact l.msg) fun u₁ ⟨hb₁, hg₁, hs₁, hf₁⟩ => ?_)
  have hr₁ : u₁.gpr .esi = BitVec.ofNat 32 i := by
    rw [hg₁ _ (by decide) (by decide) (by decide) (by decide), hu.esi]
  refine toB_ok hE hz hi hb₁ hr₁ fun u₂ hb₂ hg₂ he₂ hf₂ => ?_
  refine wp_addi fun u₃ v₃ => wp_cmpi fun u₄ g₄ _ zf₄ => WP.block_nil ?_
  have hm : u₄.mem = u₂.mem := by rw [g₄.mem, v₃.mem]
  have hr₄ : u₄.gpr .esi = BitVec.ofNat 32 (i + 1) := by
    rw [g₄.gpr, v₃.gpr, hg₂ _ (by decide) (by decide), hr₁, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      ← BitVec.ofNat_add]
  have hfB : ∀ {R : Region}, (∀ k < 4, Region.Disjoint R (bR p S k i)) → ∀ r ∈ (List.range 4).map fun k => bR p S k i,
      Region.Disjoint R r := fun hR r hr => by
    obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hr
    exact hR k' (List.mem_range.mp hk')
  have hfS : ∀ {R : Region}, Region.Disjoint R ⟨sig + BitVec.ofNat 64 (i * p.n), p.n⟩ →
      ∀ r ∈ [(⟨sig + BitVec.ofNat 64 (i * p.n), p.n⟩ : Region)], Region.Disjoint R r := fun hR r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact hR
  refine ⟨⟨hb₂.regs hm (by rw [g₄.rd, v₃.rd]) (by rw [g₄.wr, v₃.wr]) (by rw [g₄.gpr, v₃.other _ (by decide)])
      (by rw [g₄.gpr, v₃.other _ (by decide)]), hr₄, fun k hk => ?_, fun k hk i' hi' => ?_, fun i' hi' => ?_⟩, ?_⟩
  · -- The lanes' fields.
    obtain ⟨_, la₀⟩ := hu.lanes k hk
    have l₀ : LaneSet p u.mem S kp k :=
      ⟨la₀.f20, (Proof.MlKem.bytesAt_frame hu.fr (fB_AZ hE hz hk (o := 16) (by decide) hi) (by decide)).trans
          (h.lanes k hk).b16,
        (Proof.MlKem.bytesAt_frame hu.fr (fB_AZ hE hz hk (o := 20) (by decide) hi) (by decide)).trans (h.lanes k hk).b20,
        (Proof.MlKem.bytesAt_frame hu.fr (fB_AZ hE hz hk (o := 24) (by decide) hi) (by decide)).trans (h.lanes k hk).b24,
        (Proof.MlKem.bytesAt_frame hu.fr (fB_AZ hE hz hk (o := 28) (by decide) hi) (by decide)).trans (h.lanes k hk).b28⟩
    have l₁ := l₀.frame hf₁ (hfS (scr_sig hE hi (a := Layout.laneA k + p.n + 20) (l := 4)
        (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk, hn])))
      fun o _ ho => hfS (scr_sig hE hi (a := Layout.laneB k + p.n + o) (l := 4)
        (by rw [laneB_eq, oSigTmp_eq]; omega_using [hk, hn, ho]))
    rw [hm]
    exact l₁.frame hf₂ (hfB fun k' hk' => (bR_la hz hk' hi hk (o := 20) (l := 4) (by omega_using [hn]) S).symm)
      fun o ho₁ ho => hfB fun k' hk' => (bR_fB hz hk' hi hk ho₁ (by omega_using [ho]) S).symm
  · -- The ends of the chains.
    have hi'l : i' < p.len := by omega_using [hi', hi]
    rw [hm]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | rfl
    · show bytesAt _ _ _ = _
      rw [Proof.MlKem.bytesAt_frame hf₂ (hfB fun k' hk' => bR_disj hz hk hi'l hk' hi (Or.inr (by omega_using [hlt])) S)
          (by omega_using [hn]),
        Proof.MlKem.bytesAt_frame hf₁ (hfS (bR_sig hE hz hk hi'l hi)) (by omega_using [hn]),
        Proof.MlKem.bytesAt_frame hu.fr (bR_AZ hE hz hk hi'l hi) (by omega_using [hn])]
      exact h.ends k hk i' hlt
    · show bytesAt _ _ _ = _
      rw [he₂ k hk]
      obtain ⟨_, la₀⟩ := hu.lanes k hk
      show bytesAt _ _ _ = _
      rw [Proof.MlKem.bytesAt_frame hf₁ (hfS (scr_sig hE hi (a := Layout.laneA k + p.n + 32) (l := p.n)
        (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk, hn]))) (by omega_using [hn])]
      exact la₀.msg
  · -- The signature's chains.
    rw [hm]
    show bytesAt _ _ _ = _
    rw [Proof.MlKem.bytesAt_frame hf₂ (hfB fun k' hk' => (bR_sig hE hz hk' hi hi').symm) (by omega_using [hn])]
    by_cases e : i' = i
    · subst e
      show sigC p u₁.mem sig i' = _
      rw [hs₁, hu.sigc]
      refine (sig_step (InR kp idx) (fun x => wotsChainAt p skSeed pkSeed a16 idx i' x) _).trans ?_
      have hd := hE.dig i' hi'
      by_cases hP : InR kp idx
      · rw [ite_eq_left (⟨hP, by omega_using [hd]⟩ : InR kp idx ∧ digitAt σ.mem S i' < 15 + 1),
          ite_eq_left (⟨hP, Nat.lt_succ_self i'⟩ : InR kp idx ∧ i' < i' + 1)]
      · rw [ite_eq_right (fun h' => hP h'.1), ite_eq_right (fun h' => hP h'.1), h.sigs i' hi',
          ite_eq_right (fun h' => hP h'.1)]
    · rw [Proof.MlKem.bytesAt_frame hf₁ (hfS (sig_AZ hE hz hi hi' e _ (by simp [AZ]))) (by omega_using [hn]),
        Proof.MlKem.bytesAt_frame hu.fr (sig_AZ hE hz hi hi' e) (by omega_using [hn])]
      show sigC p t₀.mem sig i' = _
      rw [h.sigs i' hi']
      by_cases hc : InR kp idx ∧ i' < i
      · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, by omega_using [hc.2]⟩]
      · rw [ite_eq_right hc, ite_eq_right (fun h' => hc ⟨h'.1, by omega_using [h'.2, e]⟩)]
  · rw [v₃.gpr, hg₂ _ (by decide) (by decide), hr₁, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      ← BitVec.ofNat_add] at zf₄
    exact zf_ne (by omega_using [hi, hl67]) (by omega_using [hl67]) (by omega_using [hi]) zf₄

/-! ## Before the first chain -/

theorem chain0 (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) {t : State}
    (h : SetupPost p stk4 σ S sig kp t) : ChainInv p stk4 σ S sig kp idx pkSeed a16 skSeed 0 t := by
  refine ⟨h.base, by rw [h.esi]; rfl, h.lanes, fun _ _ _ hi => absurd hi (by omega_using []), fun i hi => ?_⟩
  rw [ite_eq_right (fun h' => absurd h'.2 (by omega_using []))]
  have hsig : ∀ r ∈ [(⟨S, Layout.oSigTmp⟩ : Region)], Region.Disjoint ⟨sig + BitVec.ofNat 64 (i * p.n), p.n⟩ r := by
    intro r hr; simp only [List.mem_singleton] at hr; subst hr
    have := hE.dsig (o := i * p.n) (l := p.n) (a := 0) (m := Layout.oSigTmp) (chain_le hi) (by omega_using [])
    rwa [show at' S 0 = S by simp [at']] at this
  show bytesAt _ _ _ = _
  rw [Proof.MlKem.bytesAt_frame h.scr hsig (by have := hE.sig_fit; omega_using [this, chain_le hi])]
  refine Proof.MlKem.bytesAt_frame (pushed_frame (rs := Impl.MlKem.X86.saveRegs) (by decide) (by
      have := hE.esp36; show 16 ≤ _; omega_using [this])) (fun r hr => ?_) (by
    have := hE.sig_fit; omega_using [this, chain_le hi])
  simp only [List.mem_singleton] at hr; subst hr
  exact ((hE.reg.stk_out.sub_right (Offset.sub_base sig (chain_le hi))).sub_left hE.frame_sub).symm

end VG.Proof.SlhDsa.X86.Wots4

/-! ## The public keys, and the postcondition

The public keys: `T_len` of the chain ends in the lanes of `B`
(`leavesCall`), copied to the nodes (`leafCopy_ok`); and the contract's
postcondition from what holds at the end of the leaf's body (`post_ok`).
-/

namespace VG.Proof.SlhDsa.X86.Wots4

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86
open VG.Proof.MlKem.X86 (P0 E0 frameR P0_esp P0_wr LeafPost)
open VG.Proof.SlhDsa (fld)

variable {p : Params} {stk4 : Nat} {σ : State} {S sig : Addr} {kp idx : Nat} {pkSeed a16 skSeed : List Byte}

theorem bytesAt_flat (m : Mem) (S : Addr) (b n : Nat) :
    ∀ L, bytesAt m (at' S b) (L * n) = (List.range L).flatMap fun i => bytesAt m (at' S (b + i * n)) n
  | 0 => by simp [bytesAt]
  | L + 1 => by
    rw [Nat.add_mul, Nat.one_mul, bytesAt_split, bytesAt_flat m S b n L, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]

theorem flatMap_range_congr {f g : Nat → List Byte} : ∀ {K : Nat}, (∀ i < K, f i = g i) →
    (List.range K).flatMap f = (List.range K).flatMap g
  | 0, _ => rfl
  | K + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, flatMap_range_congr fun i hi => h i (by omega_using [hi]),
      List.flatMap_singleton, List.flatMap_singleton, h K (by omega_using [])]

theorem w_eq (hz : Sz p) : p.w - 1 = 15 := by simp [Params.w, hz.lgw]

/-- `wots_pkGen`, as `T_len` of the chain ends. -/
theorem pkGen_eq (hz : Sz p) (h16 : a16.length = 16) (hpk : pkSeed.length = p.n) {κ : Nat} (hκ : κ < 2 ^ 32) :
    wotsPkGen p skSeed pkSeed (wotsAdrs a16 κ) = (famOf p).th pkSeed (pkSeed ++ fld a16 WOTS_PK κ 0 0 ++
      (List.range p.len).flatMap fun i => wotsChainAt p skSeed pkSeed a16 κ i 15) p.n := by
  have e : wotsPkGen p skSeed pkSeed (wotsAdrs a16 κ) = T p pkSeed (wotsPkAdrs (wotsAdrs a16 κ))
      ((List.range p.len).flatMap fun i => wotsChainAt p skSeed pkSeed a16 κ i (p.w - 1)) := rfl
  rw [e, w_eq hz, VG.Proof.SlhDsa.wotsAdrs_fld h16, VG.Proof.SlhDsa.wotsPkAdrs_fld h16 _ _ _ _ hκ,
    hz.fam.tw.T _ _ _ hpk (VG.Proof.SlhDsa.fld_length h16 _ _ _ _)]

/-! ## The public keys -/

/-- After `T_len`: the public keys in the lanes of `B`. -/
structure LeavesMid (p : Params) (stk4 : Nat) (σ : State) (S sig : Addr) (kp idx : Nat) (pkSeed a16 skSeed : List Byte)
    (t : State) : Prop where
  base : Base p stk4 σ S sig kp t
  pks : ∀ k < 4, bytesAt t.mem (at' S (Layout.laneB k + p.n + 32)) p.n = wotsPkGen p skSeed pkSeed (wotsAdrs a16 (kp + k))
  sigs : ∀ i' < p.len, sigC p t.mem sig i' = if InR kp idx then
    wotsChainAt p skSeed pkSeed a16 idx i' (digitAt σ.mem S i') else sigC p σ.mem sig i'

theorem leavesCall (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {t t' : State}
    (h : ChainInv p stk4 σ S sig kp idx pkSeed a16 skSeed p.len t)
    (tp : TPost (famOf p) p.n Layout.oB Layout.strideB ((L p).n + 32 + (L p).len * (L p).n) stk4 t t') :
    LeavesMid p stk4 σ S sig kp idx pkSeed a16 skSeed t' := by
  have hkp := hE.kp_lt hz
  have h16 := a16_length hE.env
  obtain ⟨hb', _, hout, hf'⟩ := h.base.tpost hE hz (Or.inr ⟨rfl, rfl⟩) tp
  refine ⟨hb', fun k hk => ?_, fun i' hi' => ?_⟩
  · have hmsg : bytesAt t.mem (at' S (3808 + k * 2208)) (p.n + 32 + p.len * p.n) =
        pkSeed ++ fld a16 WOTS_PK (kp + k) 0 0 ++
          (List.range p.len).flatMap fun i => wotsChainAt p skSeed pkSeed a16 (kp + k) i 15 := by
      have henv := h.base.env hE hz
      obtain ⟨_, b16, b20, b24, b28⟩ := h.lanes k hk
      simp only [fB] at b16 b20 b24 b28
      rw [show 3808 + k * 2208 = Layout.laneB k by rw [laneB_eq]; omega_using [], lane_msg, henv.seedB k hk,
        henv.adrsB k hk, b16, b20, b24, b28, bytesAt_flat]
      rw [flatMap_range_congr fun i hi => h.ends k hk i hi]
      simp only [fld, List.append_assoc, WOTS_PK]
    have e := hout k hk
    rw [show (L p).n + 32 + (L p).len * (L p).n = p.n + 32 + p.len * p.n from rfl, hmsg,
      show 3808 + k * 2208 + p.n + 32 = Layout.laneB k + p.n + 32 by rw [laneB_eq]; omega_using []] at e
    rw [e, pkGen_eq hz h16 (pk_length hE.env) (by omega_using [hkp, hk])]
  · rw [sig_t4 hE hz (Or.inr ⟨rfl, rfl⟩) hi' hf', h.sigs i' hi']
    by_cases hP : InR kp idx
    · rw [ite_eq_left ⟨hP, hi'⟩, ite_eq_left hP]
    · rw [ite_eq_right (fun h' => hP h'.1), ite_eq_right hP]

/-- The node of key pair `kp + k`. -/
abbrev nR (p : Params) (S : Addr) (kp k : Nat) : Region := ⟨at' S (Layout.oN + kp * p.n + p.n * k), p.n⟩

theorem nR_fit (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) {k : Nat} (hk : k < 4) :
    Layout.oN + kp * p.n + p.n * k + p.n ≤ 29280 := by
  have hkp := hE.kpN
  rw [nodeSlots_eq, Nat.add_mul] at hkp
  have : p.n * k + p.n ≤ 4 * p.n := by
    have := Nat.mul_le_mul_left p.n (show k + 1 ≤ 4 by omega_using [hk]); rw [Nat.mul_add, Nat.mul_one] at this
    omega_using [this]
  rw [oN_eq]; omega_using [hkp, this]

/-- What holds at the end of the leaf's body. -/
structure Done (p : Params) (stk4 : Nat) (σ : State) (S sig : Addr) (kp idx : Nat) (pkSeed a16 skSeed : List Byte)
    (t : State) : Prop where
  base : Base p stk4 σ S sig kp t
  nodes : ∀ k < 4, bytesAt t.mem (at' S (Layout.oN + (kp + k) * p.n)) p.n =
    wotsPkGen p skSeed pkSeed (wotsAdrs a16 (kp + k))
  sigs : ∀ i' < p.len, sigC p t.mem sig i' = if InR kp idx then
    wotsChainAt p skSeed pkSeed a16 idx i' (digitAt σ.mem S i') else sigC p σ.mem sig i'

/-- `edx ← scratch + oN + kp·n`, and the public keys to the nodes. -/
theorem leafCopy_ok (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {t₁ : State}
    (h : LeavesMid p stk4 σ S sig kp idx pkSeed a16 skSeed t₁) :
    WP isa (.block (Wots.leafPtr (L p) ++ (List.range 4).flatMap fun k =>
      copyWords .edx ((L p).n * k) .ebx (Layout.laneB k + (L p).msgOff) ((L p).n / 4))) t₁
      (Done p stk4 σ S sig kp idx pkSeed a16 skSeed) := by
  have hn := hz.n32
  have h4 := hz.n4
  have hkp := hE.kp_lt hz
  have hb₁ := h.base
  simp only [Wots.leafPtr, Wots.aKp, argAt, at_, List.append_assoc, List.cons_append, List.nil_append]
  refine wp_ldm (B := σ.gpr .esp - 16) (o := 20) hb₁.esp (by rw [arg_addr0]; exact hb₁.argIn hE (by decide))
    fun t₂ u₂ => ?_
  rw [arg_addr0, hb₁.arg hE hz (by decide), hE.arg0] at u₂
  refine mulN_ok (n := p.n) (x := kp) u₂.gpr fun t₃ u₃ => wp_add fun t₄ u₄ _ => wp_addi fun t₅ u₅ => ?_
  have hm₅ : t₅.mem = t₁.mem := by rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem]
  have hg₅ : ∀ g, g ≠ .edx → t₅.gpr g = t₁.gpr g := fun g h₂ => by
    rw [u₅.other _ h₂, u₄.other _ h₂, u₃.other _ h₂, u₂.other _ h₂]
  have hb₅ : Base p stk4 σ S sig kp t₅ := hb₁.regs hm₅ (by rw [u₅.rd, u₄.rd, u₃.rd, u₂.rd])
    (by rw [u₅.wr, u₄.wr, u₃.wr, u₂.wr]) (hg₅ _ (by decide)) (hg₅ _ (by decide))
  have hdx : t₅.gpr .edx = σ.gpr .ebx + BitVec.ofNat 32 (kp * p.n + Layout.oN) := by
    rw [u₅.gpr, u₄.gpr, u₃.gpr, u₄.other _ (by decide) |>.symm.trans (u₄.other _ (by decide)),
      u₃.other _ (by decide), u₂.other _ (by decide), hb₁.ebx, BitVec.add_comm (BitVec.ofNat 32 (kp * p.n)),
      BitVec.add_assoc, BitVec.ofNat_add]
  refine WP.mono (wp_range_flatMap 4 (P := fun K u => Base p stk4 σ S sig kp u ∧ (∀ g, g ≠ .eax → u.gpr g = t₅.gpr g) ∧
      (∀ k < K, bytesAt u.mem (at' S (Layout.oN + kp * p.n + p.n * k)) p.n =
        wotsPkGen p skSeed pkSeed (wotsAdrs a16 (kp + k))) ∧
      Frame ((List.range K).map fun k => nR p S kp k) t₅.mem u.mem)
    ⟨hb₅, fun _ _ => rfl, fun _ h => absurd h (by omega_using []), by simpa using Frame.refl [] t₅.mem⟩
    fun K hK u hu => ?_) fun u hu => ?_
  · have hdxu : u.gpr .edx = σ.gpr .ebx + BitVec.ofNat 32 (kp * p.n + Layout.oN) := by rw [hu.2.1 _ (by decide), hdx]
    have hfit := nR_fit hE hK
    have hnK : p.n * K ≤ 32 * 4 := Nat.mul_le_mul hn (Nat.le_of_lt hK)
    refine WP.mono (copyWords_ok (s := u) (by decide) (by decide) hdxu hu.1.ebx
      (D := at' S (Layout.oN + kp * p.n + p.n * K)) (A := at' S (Layout.laneB K + p.n + 32))
      (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) ?_ (by omega_using [h4, hn])) fun u' c => ?_
    · rw [hE.addr_Sk (by rw [oN_eq] at hfit ⊢; omega_using [hfit, hj, h4]), Offset.add_add]
      exact congrArg (fun x => S + BitVec.ofNat 64 x) (by omega_using [])
    · rw [hE.addr_S (by simp only [Layout.msgOff]; rw [laneB_eq]; omega_using [hj, hK, h4, hn]), Offset.add_add]
      simp only [Layout.msgOff, Nat.add_assoc]
    · rw [Offset.add_add]; exact hE.inScr hu.1.wr (by omega_using [hfit, hj, h4])
    · rw [Offset.add_add]; exact hE.inScr' hu.1.wr (by rw [laneB_eq]; omega_using [hj, hK, h4, hn])
    · rw [h4]
      exact Entry.dscr (Or.inr (by rw [laneB_eq, oN_eq]; omega_using [hK, hn])) (by omega_using [hfit])
        (by rw [laneB_eq]; omega_using [hK, hn])
    rw [h4] at c
    have hf' : Frame [nR p S kp K] u.mem u'.mem := c.frame
    refine ⟨hu.1.ofFrame c.rd c.wr (c.gpr _ (by decide)) (c.gpr _ (by decide)) hf'
      (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        refine ⟨⟨at' S (Layout.oN + kp * p.n), 4 * p.n⟩, by simp [wch, wotsChanges], Offset.sub S (by omega_using []) ?_⟩
        have := Nat.mul_le_mul_left p.n (show K + 1 ≤ 4 by omega_using [hK]); rw [Nat.mul_add, Nat.mul_one] at this
        omega_using [this]),
      fun g hg => by rw [c.gpr g hg, hu.2.1 g hg], fun k hk => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
      · rw [Proof.MlKem.bytesAt_frame hf' (fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr
            have hf₂ := nR_fit hE (show k < 4 by omega_using [hk', hK])
            refine Entry.dscr (Or.inl ?_) (by omega_using [hf₂]) (by omega_using [hfit])
            have := Nat.mul_le_mul_left p.n (show k + 1 ≤ K by omega_using [hk']); rw [Nat.mul_add, Nat.mul_one] at this
            omega_using [this]) (by omega_using [hn]),
          hu.2.2.1 k hk']
      · rw [bytesAt_ext (a := at' S (Layout.laneB k + p.n + 32)) fun q hq => c.bytes q hq,
          Proof.MlKem.bytesAt_frame hu.2.2.2 (fun r hr => by
            obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hr
            have hf₂ := nR_fit hE (show k' < 4 by have := List.mem_range.mp hk'; omega_using [this, hK])
            exact Entry.dscr (Or.inl (by rw [laneB_eq, oN_eq]; omega_using [hK, hn]))
              (by rw [laneB_eq]; omega_using [hK, hn]) (by omega_using [hf₂])) (by omega_using [hn]),
          hm₅, h.pks k hK]
    · rw [List.range_succ, List.map_append, List.map_singleton]
      exact frame_cat hu.2.2.2 hf'
  · obtain ⟨hb, _, hn', hf⟩ := hu
    refine ⟨hb, fun k hk => ?_, fun i' hi' => ?_⟩
    · rw [show Layout.oN + (kp + k) * p.n = Layout.oN + kp * p.n + p.n * k by rw [Nat.add_mul, Nat.mul_comm k]; omega_using []]
      exact hn' k hk
    · rw [← h.sigs i' hi', ← hm₅]
      exact Proof.MlKem.bytesAt_frame hf (fun r hr => by
        obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hr
        have hf₂ := nR_fit hE (show k' < 4 from List.mem_range.mp hk')
        exact hE.dsig (chain_le hi') (by rw [oSigTmp_eq]; omega_using [hf₂])) (by omega_using [hn])

/-! ## The contract's postcondition -/

/-- What `wotsLeaves4` may change is in what the contract allows. -/
theorem wch_sub (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) :
    ∀ r ∈ wch p stk4 σ S sig kp, ∃ R ∈ wotsChanges p S kp ++ [⟨sig, p.len * p.n⟩, below (σ.gpr .esp) (stk4 + 36)],
      Region.Sub r R := by
  intro r hr
  simp only [wch, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | rfl | rfl
  · exact ⟨r, List.mem_append_left _ hr, fun _ h => h⟩
  · exact ⟨_, by simp, fun _ h => h⟩
  · exact ⟨_, by simp, hE.stk_sub⟩

/-- What the leaf leaves of its body's work. -/
theorem leaf_bytes {s' t : State} (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed)
    (hf : Frame [frameR σ] t.mem s'.mem) {a : Addr} {l : Nat}
    (hd : Region.Disjoint ⟨a, l⟩ (below (σ.gpr .esp) (stk4 + 36))) (hl : l ≤ 2 ^ 64) :
    bytesAt s'.mem a l = bytesAt t.mem a l :=
  Proof.MlKem.bytesAt_frame hf (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact hd.sub_right hE.frame_sub) hl

theorem sig_flat (m : Mem) (sig : Addr) (n L : Nat) :
    bytesAt m sig (L * n) = (List.range L).flatMap fun i => bytesAt m (sig + BitVec.ofNat 64 (i * n)) n := by
  have := bytesAt_flat m sig 0 n L
  simp only [at', Nat.zero_add] at this
  rwa [show sig + BitVec.ofNat 64 0 = sig from BitVec.add_zero sig] at this

/-- The contract's postcondition, from what holds at the end of the leaf's body. -/
theorem post_ok (hE : Entry p stk4 σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {s' : State}
    (h : LeafPost (Done p stk4 σ S sig kp idx pkSeed a16 skSeed) σ s') :
    (wots4Contract p (stk4 + 36)).post σ s' := by
  have hn := hz.n32
  obtain ⟨_, _, _, t, hd, hf, _⟩ := h
  have hS : scrA σ = S := hE.S_eq
  have hsc : ∀ {a l : Nat}, a + l ≤ 65536 → Region.Disjoint ⟨at' S a, l⟩ (below (σ.gpr .esp) (stk4 + 36)) :=
    fun h => (hE.dstk0 h).symm
  have hsg : ∀ {o l : Nat}, o + l ≤ p.len * p.n →
      Region.Disjoint ⟨sig + BitVec.ofNat 64 o, l⟩ (below (σ.gpr .esp) (stk4 + 36)) :=
    fun h => (hE.reg.stk_out.sub_right (Offset.sub_base sig h)).symm
  intro pkSeed' a16' skSeed' henv' hsk'
  simp only [hS] at henv' hsk' ⊢
  have e₁ : pkSeed' = pkSeed := by rw [← henv'.seedA 0 (by decide), hE.env.seedA 0 (by decide)]
  have e₂ : a16' = a16 := by rw [← henv'.adrsA 0 (by decide), hE.env.adrsA 0 (by decide)]
  have e₃ : skSeed' = skSeed := by rw [← hsk', hE.sk]
  subst e₁ e₂ e₃
  rw [show (arg σ 0).toNat = kp from hE.kp_eq, show (arg σ 1).setWidth 64 = sig from hE.sig_eq,
    show (arg σ 2).toNat = idx from hE.idx_eq]
  have henvt := hd.base.env hE hz
  refine ⟨⟨?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩, fun k hk => ?_,
    fun hP i hi => ?_, fun hP => ?_, ?_⟩
  · exact (famOf p).tab_congr henvt.rc fun q h₁ h₂ => by
      have := leaf_bytes hE hf (a := at' S q) (l := 1) (hsc (by omega_using [h₂])) (by decide)
      simpa [bytesAt] using this
  · rw [leaf_bytes hE hf (hsc (by rw [laneA_eq]; omega_using [hk, hn])) (by omega_using [hn])]; exact henvt.seedA k hk
  · rw [leaf_bytes hE hf (hsc (by rw [laneB_eq]; omega_using [hk, hn])) (by omega_using [hn])]; exact henvt.seedB k hk
  · rw [leaf_bytes hE hf (hsc (by rw [laneA_eq]; omega_using [hk, hn])) (by decide)]; exact henvt.adrsA k hk
  · rw [leaf_bytes hE hf (hsc (by rw [laneB_eq]; omega_using [hk, hn])) (by decide)]; exact henvt.adrsB k hk
  · have hf₂ := nR_fit hE hk
    rw [leaf_bytes hE hf (hsc (by
      rw [show Layout.oN + (kp + k) * p.n = Layout.oN + kp * p.n + p.n * k by
        rw [Nat.add_mul, Nat.mul_comm k]; omega_using []]; omega_using [hf₂])) (by omega_using [hn])]
    exact hd.nodes k hk
  · rw [leaf_bytes hE hf (hsg (chain_le hi)) (by omega_using [hn])]
    have := hd.sigs i hi; rw [ite_eq_left hP] at this; exact this
  · have hlt : p.len * p.n ≤ 2 ^ 64 := by have := hz.lenN; omega_using [this]
    rw [leaf_bytes hE hf hE.reg.stk_out.symm hlt, sig_flat, sig_flat]
    exact flatMap_range_congr fun i hi => by have := hd.sigs i hi; rw [ite_eq_right hP] at this; exact this
  · -- The frame: the push, the body, the leaf's pop.
    have h16 : 16 ≤ (σ.gpr .esp).toNat := by have := hE.esp36; omega_using [this]
    have fp : Frame [below (σ.gpr .esp) 16] σ.mem (P0 σ).mem :=
      pushed_frame (rs := Impl.MlKem.X86.saveRegs) (by decide) h16
    refine ((fp.sub fun r hr => ?_).trans (hd.base.frame.sub (wch_sub hE))).trans (hf.sub fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, by simp, hE.frame_sub⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, by simp, hE.frame_sub⟩

end VG.Proof.SlhDsa.X86.Wots4
