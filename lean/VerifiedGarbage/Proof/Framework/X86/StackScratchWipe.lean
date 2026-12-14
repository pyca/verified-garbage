module

public import VerifiedGarbage.Proof.Framework.X86.StackScratch
public import VerifiedGarbage.Proof.Framework.X86.Scrub
import VerifiedGarbage.Proof.Framework.X86.Exec
import VerifiedGarbage.Proof.Framework.X86.Reduce
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Contract

/-!
# A scratch buffer on the stack, wiped after use (x86)

`Verified.stackScratchWiped`: as `Verified.stackScratch`, for
`withStackScratchWiped`, which zeroes the first `words` doublewords of the
buffer after the code. The wipe stores only into the buffer, within the
frame (`wipe_run`: 16 bytes at a time through `xmm0`, the last doublewords
through `ecx`, both zeroed), so the run of the code followed by the wipe keeps what the
calling convention requires and the return value, and its trace depends only
on the stack pointer. The postcondition holds of the memory after the wipe
if it reads the memory on return only within the function's buffers
(`hpostOut`), which are disjoint from the frame.
-/

@[expose] public section

namespace VG.X86

open VG.Impl.StackScratch.X86

/-- The trace of `wipeStores off words` from a state whose `esp` is `E`. -/
def wipeTrace4 (E : BitVec 32) (off words : Nat) : List Leak :=
  (List.range words).map fun k => .addr ((E + BitVec.ofNat 32 (off + 4 * k)).setWidth 64)

/-- The trace of `wipeStores16 off n` from a state whose `esp` is `E`. -/
def wipeTrace16 (E : BitVec 32) (off n : Nat) : List Leak :=
  (List.range n).map fun k => .addr ((E + BitVec.ofNat 32 (off + 16 * k)).setWidth 64)

/-- The trace of `wipe off words` from a state whose `esp` is `E`. -/
def wipeTrace (E : BitVec 32) (off words : Nat) : List Leak :=
  wipeTrace16 E off (words / 4) ++ wipeTrace4 E (off + 16 * (words / 4)) (words % 4)

/-- The registers the wipe sets: `xmm0` and `ecx`, to zero. -/
def wipeRegs (u : State) : State := (u.setXmm .xmm0 0).setReg .ecx 0

theorem wipeRegs_gpr {u : State} {r : Reg} (h : r ≠ .ecx) : (wipeRegs u).gpr r = u.gpr r := by
  simp [wipeRegs, State.setReg, State.setXmm, h]

theorem wipeRegs_ecx (u : State) : (wipeRegs u).gpr .ecx = 0 := by
  simp [wipeRegs, State.setReg]

theorem wipeRegs_xmm0 (u : State) : (wipeRegs u).xmm .xmm0 = 0 := by
  simp [wipeRegs, State.setReg, State.setXmm]

theorem wipeRegs_mem (u : State) : (wipeRegs u).mem = u.mem := rfl
theorem wipeRegs_rd (u : State) : (wipeRegs u).rd = u.rd := rfl
theorem wipeRegs_wr (u : State) : (wipeRegs u).wr = u.wr := rfl

theorem wipeStores_succ (off w : Nat) :
    wipeStores off (w + 1) = wipeStores off w ++ ([.store ⟨.esp, off + 4 * w⟩ .ecx] : List Instr) := by
  simp only [wipeStores, List.range_succ, List.map_append, List.map_cons, List.map_nil]

theorem wipeStores16_succ (off w : Nat) :
    wipeStores16 off (w + 1) = wipeStores16 off w ++ ([.movdquStore ⟨.esp, off + 16 * w⟩ .xmm0] : List Instr) := by
  simp only [wipeStores16, List.range_succ, List.map_append, List.map_cons, List.map_nil]

/-- The stores of `wipeStores` change memory only in the region `R`, which
holds each of them and which `u` may write. -/
theorem wipeStores_run (R : Region) (u : State) (hR : R ∈ u.wr) (off : Nat) : ∀ words,
    (∀ k < words, R.Contains ((u.gpr .esp + BitVec.ofNat 32 (off + 4 * k)).setWidth 64) 4) →
    ∃ m', execBlock isa (wipeStores off words) u =
        some ({ u with mem := m' }, wipeTrace4 (u.gpr .esp) off words) ∧ Frame [R] u.mem m'
  | 0, _ => ⟨u.mem, rfl, Frame.refl _ _⟩
  | w + 1, hc => by
    obtain ⟨m', he, hf⟩ := wipeStores_run R u hR off w fun k hk => hc k (by omega_using [hk])
    have hin : InRegions u.wr ((u.gpr .esp + BitVec.ofNat 32 (off + 4 * w)).setWidth 64) 4 :=
      ⟨R, hR, hc w (by omega_using [])⟩
    refine ⟨m'.writeW ((u.gpr .esp + BitVec.ofNat 32 (off + 4 * w)).setWidth 64) (u.gpr .ecx), ?_,
      hf.writeW (List.mem_singleton_self _) _ (hc w (by omega_using []))⟩
    rw [wipeStores_succ, execBlock_append, he]
    simp only [Option.bind_some, execBlock, isa, exec, State.store32, State.ea, hin, ↓reduceIte,
      Option.map_some, addrs, List.map_cons, List.map_nil, List.append_nil, wipeTrace4,
      List.range_succ, List.map_append]

/-- The stores of `wipeStores16` change memory only in the region `R`, which
holds each of them and which `u` may write. -/
theorem wipeStores16_run (R : Region) (u : State) (hR : R ∈ u.wr) (off : Nat) : ∀ n,
    (∀ k < n, R.Contains ((u.gpr .esp + BitVec.ofNat 32 (off + 16 * k)).setWidth 64) 16) →
    ∃ m', execBlock isa (wipeStores16 off n) u =
        some ({ u with mem := m' }, wipeTrace16 (u.gpr .esp) off n) ∧ Frame [R] u.mem m'
  | 0, _ => ⟨u.mem, rfl, Frame.refl _ _⟩
  | w + 1, hc => by
    obtain ⟨m', he, hf⟩ := wipeStores16_run R u hR off w fun k hk => hc k (by omega_using [hk])
    have hin : InRegions u.wr ((u.gpr .esp + BitVec.ofNat 32 (off + 16 * w)).setWidth 64) 16 :=
      ⟨R, hR, hc w (by omega_using [])⟩
    refine ⟨m'.writeW ((u.gpr .esp + BitVec.ofNat 32 (off + 16 * w)).setWidth 64) (u.xmm .xmm0), ?_,
      hf.writeW (List.mem_singleton_self _) _ (hc w (by omega_using []))⟩
    rw [wipeStores16_succ, execBlock_append, he]
    simp only [Option.bind_some, execBlock, isa, exec, State.store128, State.ea, hin, ↓reduceIte,
      Option.map_some, addrs, List.map_cons, List.map_nil, List.append_nil, wipeTrace16,
      List.range_succ, List.map_append]

/-- `wipe off words` from `u`, with the `words` doublewords at `esp + off` in
the region `R`, which `u` may write (`hc` for each doubleword, `hc16` for
each 16 bytes of the first `4 (words / 4)`): it sets `xmm0` and `ecx` to
zero and changes memory only in `R`, with a trace of the addresses alone. -/
theorem wipe_run (R : Region) (u : State) (off words : Nat) (hR : R ∈ u.wr)
    (hc : ∀ k < words, R.Contains ((u.gpr .esp + BitVec.ofNat 32 (off + 4 * k)).setWidth 64) 4)
    (hc16 : ∀ k < words / 4, R.Contains ((u.gpr .esp + BitVec.ofNat 32 (off + 16 * k)).setWidth 64) 16) :
    ∃ m', execBlock isa (wipe off words) u =
        some ({ wipeRegs u with mem := m' }, wipeTrace (u.gpr .esp) off words) ∧
      Frame [R] u.mem m' := by
  have hsp : (wipeRegs u).gpr .esp = u.gpr .esp := wipeRegs_gpr (by decide)
  obtain ⟨m₁, he₁, hf₁⟩ := wipeStores16_run R (wipeRegs u) (by rw [wipeRegs_wr]; exact hR) off (words / 4)
    (by rw [hsp]; exact hc16)
  obtain ⟨m₂, he₂, hf₂⟩ := wipeStores_run R { wipeRegs u with mem := m₁ } (by exact hR)
    (off + 16 * (words / 4)) (words % 4) (fun k hk => by
      show R.Contains (((wipeRegs u).gpr .esp + _).setWidth 64) 4
      rw [hsp, show off + 16 * (words / 4) + 4 * k = off + 4 * (4 * (words / 4) + k) by omega_using []]
      exact hc _ (by omega_using [hk]))
  refine ⟨m₂, ?_, hf₁.trans hf₂⟩
  have e₀ : execBlock isa [.xop (.bin .pxor .xmm0 .xmm0), .mov .ecx (.imm 0)] u = some (wipeRegs u, []) := by
    simp [execBlock, isa, exec, readSrc, Option.map_some, addrs, srcAddrs, wipeRegs, XOp.exec, XBinOp.eval,
      BitVec.xor_self]
  rw [wipe, show (.xop (.bin .pxor .xmm0 .xmm0) :: .mov .ecx (.imm 0) ::
      (wipeStores16 off (words / 4) ++ wipeStores (off + 16 * (words / 4)) (words % 4)) : List Instr) =
      [.xop (.bin .pxor .xmm0 .xmm0), .mov .ecx (.imm 0)] ++
        (wipeStores16 off (words / 4) ++ wipeStores (off + 16 * (words / 4)) (words % 4)) from rfl,
    execBlock_append, e₀, Option.bind_some, execBlock_append, he₁, Option.bind_some, he₂]
  simp only [Option.map_some, List.nil_append, wipeTrace, hsp]

theorem wipe_noSp (off words : Nat) : NoSp (.block (wipe off words) : Prog isa) := by
  intro i hi
  simp only [instrs, wipe, wipeStores, wipeStores16, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_range] at hi
  rcases hi with rfl | rfl | ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩ <;> rfl

end VG.X86

namespace VG.X86.Scrub

open VG.Impl.StackScratch.X86

/-- A store of `w / 8` zero bytes at offset `hi` from `q`, after the bytes
from `lo` to `hi` zeroed, is the bytes from `lo` to `hi + w / 8` zeroed. -/
theorem zeroOn_writeW_top (q : Addr) {lo hi w : Nat} (hl : lo ≤ hi) (hh : hi + w / 8 ≤ 2 ^ 64) (m : Mem) :
    (zeroOn q lo hi m).writeW (q + BitVec.ofNat 64 hi) (0 : BitVec w) = zeroOn q lo (hi + w / 8) m := by
  funext x
  have e := Offset.lt_iff x q (d := hi) (n := w / 8) hh
  simp only [zeroOn, Mem.writeW, Mem.write]
  generalize (x - (q + BitVec.ofNat 64 hi)).toNat = r at e ⊢
  generalize (x - q).toNat = d at e ⊢
  repeat' split
  all_goals first | (exfalso; omega) | rfl | simp

/-- Zeroing changes memory only in the bytes zeroed. -/
theorem zeroOn_frame (q : Addr) {lo hi : Nat} (h : hi ≤ 2 ^ 64) (m : Mem) :
    Frame [⟨q + BitVec.ofNat 64 lo, hi - lo⟩] m (zeroOn q lo hi m) := by
  intro x hx
  have hc := hx _ (List.mem_singleton_self _)
  simp only [Region.Contains] at hc
  by_cases hlo : lo ≤ hi
  · have e := Offset.lt_iff x q (d := lo) (n := hi - lo) (by omega_using [hlo, h])
    simp only [zeroOn]
    split
    · next h' => exfalso; exact hc (by have := e.mpr ⟨h'.1, by omega_using [h'.2, hlo]⟩; omega_using [this])
    · rfl
  · simp only [zeroOn]
    split
    · next h' => exfalso; omega_using [h'.1, h'.2, hlo]
    · rfl

/-- `wipeStores off w` from `u`, whose `ecx` is zero and whose `esp` is `E`,
which may write the `L` bytes at offset `b` from `E`, from `off` to
`off + 4 W` among them: it zeroes the bytes at offsets `off` to `off + 4 w`
from `E`. -/
theorem wipeStores_zero (E : BitVec 32) (off W b L : Nat) (hb : b ≤ off) (hL : off + 4 * W ≤ b + L)
    (hq : E.toNat + b + L ≤ 2 ^ 32) (u : State)
    (h0 : u.gpr .ecx = 0) (h1 : u.gpr .esp = E)
    (hw : (⟨E.setWidth 64 + BitVec.ofNat 64 b, L⟩ : Region) ∈ u.wr) :
    ∀ w, w ≤ W → execBlock isa (wipeStores off w) u =
      some ({ u with mem := zeroOn (E.setWidth 64) off (off + 4 * w) u.mem }, wipeTrace4 E off w)
  | 0, _ => by
    simp only [wipeStores, List.range_zero, List.map_nil, execBlock, Nat.mul_zero, Nat.add_zero, zeroOn_self,
      wipeTrace4]
  | w + 1, hk => by
    have hlt : E.toNat + (off + 4 * w) < 2 ^ 32 := by omega_using [hk, hq, hL]
    have ha : (E + BitVec.ofNat 32 (off + 4 * w)).setWidth 64 = E.setWidth 64 + BitVec.ofNat 64 (off + 4 * w) :=
      addr_eq hlt
    rw [wipeStores_succ, execBlock_append, wipeStores_zero E off W b L hb hL hq u h0 h1 hw w (by omega_using [hk])]
    have hin : InRegions ({ u with mem := zeroOn (E.setWidth 64) off (off + 4 * w) u.mem } : State).wr
        ((({ u with mem := zeroOn (E.setWidth 64) off (off + 4 * w) u.mem } : State).gpr .esp +
          BitVec.ofNat 32 (off + 4 * w)).setWidth 64) 4 :=
      ⟨_, hw, by
        show (⟨E.setWidth 64 + BitVec.ofNat 64 b, L⟩ : Region).Contains
          ((u.gpr .esp + BitVec.ofNat 32 (off + 4 * w)).setWidth 64) 4
        rw [h1, ha]
        exact Offset.contains _ (by omega_using [hb]) (by omega_using [hk, hL]) (by omega_using [hk, hq])⟩
    simp only [Option.bind_some, execBlock, isa, exec, State.store32, State.ea, hin, ↓reduceIte,
      Option.map_some, addrs, List.map_cons, List.map_nil, List.append_nil, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · show { u with mem := ((zeroOn (E.setWidth 64) off (off + 4 * w) u.mem).writeW
          ((u.gpr .esp + BitVec.ofNat 32 (off + 4 * w)).setWidth 64) (u.gpr .ecx)) } = _
      rw [h1, h0, ha, zeroOn_writeW_top _ (by omega_using []) (by omega_using [hk, hq, hL]),
        show off + 4 * w + 32 / 8 = off + 4 * (w + 1) by omega_using []]
    · show wipeTrace4 E off w ++ [.addr ((u.gpr .esp + BitVec.ofNat 32 (off + 4 * w)).setWidth 64)] = _
      rw [h1]
      simp only [wipeTrace4, List.range_succ, List.map_append, List.map_cons, List.map_nil]

/-- `wipeStores16 off w` from `u`, whose `xmm0` is zero and whose `esp` is
`E`, which may write the `L` bytes at offset `b` from `E`, from `off` to
`off + 16 W` among them: it zeroes the bytes at offsets `off` to
`off + 16 w` from `E`. -/
theorem wipeStores16_zero (E : BitVec 32) (off W b L : Nat) (hb : b ≤ off) (hL : off + 16 * W ≤ b + L)
    (hq : E.toNat + b + L ≤ 2 ^ 32) (u : State)
    (h0 : u.xmm .xmm0 = 0) (h1 : u.gpr .esp = E)
    (hw : (⟨E.setWidth 64 + BitVec.ofNat 64 b, L⟩ : Region) ∈ u.wr) :
    ∀ w, w ≤ W → execBlock isa (wipeStores16 off w) u =
      some ({ u with mem := zeroOn (E.setWidth 64) off (off + 16 * w) u.mem }, wipeTrace16 E off w)
  | 0, _ => by
    simp only [wipeStores16, List.range_zero, List.map_nil, execBlock, Nat.mul_zero, Nat.add_zero, zeroOn_self,
      wipeTrace16]
  | w + 1, hk => by
    have hlt : E.toNat + (off + 16 * w) < 2 ^ 32 := by omega_using [hk, hq, hL]
    have ha : (E + BitVec.ofNat 32 (off + 16 * w)).setWidth 64 = E.setWidth 64 + BitVec.ofNat 64 (off + 16 * w) :=
      addr_eq hlt
    rw [wipeStores16_succ, execBlock_append, wipeStores16_zero E off W b L hb hL hq u h0 h1 hw w (by omega_using [hk])]
    have hin : InRegions ({ u with mem := zeroOn (E.setWidth 64) off (off + 16 * w) u.mem } : State).wr
        ((({ u with mem := zeroOn (E.setWidth 64) off (off + 16 * w) u.mem } : State).gpr .esp +
          BitVec.ofNat 32 (off + 16 * w)).setWidth 64) 16 :=
      ⟨_, hw, by
        show (⟨E.setWidth 64 + BitVec.ofNat 64 b, L⟩ : Region).Contains
          ((u.gpr .esp + BitVec.ofNat 32 (off + 16 * w)).setWidth 64) 16
        rw [h1, ha]
        exact Offset.contains _ (by omega_using [hb]) (by omega_using [hk, hL]) (by omega_using [hk, hq])⟩
    simp only [Option.bind_some, execBlock, isa, exec, State.store128, State.ea, hin, ↓reduceIte,
      Option.map_some, addrs, List.map_cons, List.map_nil, List.append_nil, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · show { u with mem := ((zeroOn (E.setWidth 64) off (off + 16 * w) u.mem).writeW
          ((u.gpr .esp + BitVec.ofNat 32 (off + 16 * w)).setWidth 64) (u.xmm .xmm0)) } = _
      rw [h1, h0, ha, zeroOn_writeW_top _ (by omega_using []) (by omega_using [hk, hq, hL]),
        show off + 16 * w + 128 / 8 = off + 16 * (w + 1) by omega_using []]
    · show wipeTrace16 E off w ++ [.addr ((u.gpr .esp + BitVec.ofNat 32 (off + 16 * w)).setWidth 64)] = _
      rw [h1]
      simp only [wipeTrace16, List.range_succ, List.map_append, List.map_cons, List.map_nil]

/-- `wipe off words` from `u`, whose `esp` is `E`, which may write the `L`
bytes at offset `b` from `E`, the `4 words` bytes at offset `off` among
them: it sets `xmm0` and `ecx` to zero and zeroes those. -/
theorem wipe_zero (E : BitVec 32) (off words b L : Nat) (hb : b ≤ off) (hL : off + 4 * words ≤ b + L)
    (hq : E.toNat + b + L ≤ 2 ^ 32) (u : State) (h1 : u.gpr .esp = E)
    (hw : (⟨E.setWidth 64 + BitVec.ofNat 64 b, L⟩ : Region) ∈ u.wr) :
    execBlock isa (Impl.StackScratch.X86.wipe off words) u =
      some ({ wipeRegs u with mem := zeroOn (E.setWidth 64) off (off + 4 * words) u.mem },
        wipeTrace E off words) := by
  have hsp : (wipeRegs u).gpr .esp = E := (wipeRegs_gpr (by decide)).trans h1
  have he₁ := wipeStores16_zero E off (words / 4) b L hb (by omega_using [hL])
    hq (wipeRegs u) (wipeRegs_xmm0 u) hsp (by rw [wipeRegs_wr]; exact hw) (words / 4)
    (Nat.le_refl _)
  have he₂ := wipeStores_zero E (off + 16 * (words / 4)) (words % 4) b L (by omega_using [hb])
    (by omega_using [hL]) hq
    { wipeRegs u with mem := zeroOn (E.setWidth 64) off (off + 16 * (words / 4)) (wipeRegs u).mem }
    (wipeRegs_ecx u) hsp (by rw [show ({ wipeRegs u with mem := _ } : State).wr = u.wr from rfl]; exact hw)
    (words % 4) (Nat.le_refl _)
  have e₀ : execBlock isa [.xop (.bin .pxor .xmm0 .xmm0), .mov .ecx (.imm 0)] u = some (wipeRegs u, []) := by
    simp [execBlock, isa, exec, readSrc, Option.map_some, addrs, srcAddrs, wipeRegs, XOp.exec, XBinOp.eval,
      BitVec.xor_self]
  rw [Impl.StackScratch.X86.wipe, show (.xop (.bin .pxor .xmm0 .xmm0) :: .mov .ecx (.imm 0) ::
      (wipeStores16 off (words / 4) ++ wipeStores (off + 16 * (words / 4)) (words % 4)) : List Instr) =
      [.xop (.bin .pxor .xmm0 .xmm0), .mov .ecx (.imm 0)] ++
        (wipeStores16 off (words / 4) ++ wipeStores (off + 16 * (words / 4)) (words % 4)) from rfl,
    execBlock_append, e₀, Option.bind_some, execBlock_append, he₁, Option.bind_some, he₂]
  simp only [Option.map_some, List.nil_append, wipeTrace, wipeRegs_mem]
  rw [zeroOn_zeroOn _ (by omega_using []) (by omega_using []),
    show off + 16 * (words / 4) + 4 * (words % 4) = off + 4 * words by omega_using []]

/-! ### The looped wipe -/

/-- The address at offset `64 j + o` from `E`, in 64 bits. -/
theorem addrW {E : BitVec 32} {j o : Nat} (h : E.toNat + (64 * j + o) < 2 ^ 32) :
    (E + BitVec.ofNat 32 (64 * j) + BitVec.ofNat 32 o).setWidth 64 =
      E.setWidth 64 + BitVec.ofNat 64 (64 * j + o) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact addr_eq h

/-- The 16 bytes at offset `64 j + o` from `E`, within the `L` bytes at
offset `b` from `E`, are writable. -/
theorem inW {E : BitVec 32} {b L j o : Nat} (hq : E.toNat + b + L ≤ 2 ^ 32) (hb : b ≤ 64 * j + o)
    (hj : 64 * j + o + 16 ≤ b + L) {wr : List Region}
    (hw : (⟨E.setWidth 64 + BitVec.ofNat 64 b, L⟩ : Region) ∈ wr) :
    InRegions wr ((E + BitVec.ofNat 32 (64 * j) + BitVec.ofNat 32 o).setWidth 64) 16 :=
  ⟨_, hw, by
    rw [addrW (by omega_using [hq, hj])]
    exact Offset.contains _ hb hj (by omega_using [hq, hj])⟩

/-- The trace of a pass of `wipeL`'s loop that zeroes the 64 bytes at
offset `off + 64 j` from `esp = E`. -/
def bodyTrW (E : BitVec 32) (off j : Nat) : List Leak :=
  [.addr ((E + BitVec.ofNat 32 (64 * j) + BitVec.ofNat 32 off).setWidth 64),
   .addr ((E + BitVec.ofNat 32 (64 * j) + BitVec.ofNat 32 (off + 16)).setWidth 64),
   .addr ((E + BitVec.ofNat 32 (64 * j) + BitVec.ofNat 32 (off + 32)).setWidth 64),
   .addr ((E + BitVec.ofNat 32 (64 * j) + BitVec.ofNat 32 (off + 48)).setWidth 64)]

/-- A pass of `wipeL`'s loop from `ecx = E + 64 (j + 1)`: the 64 bytes at
offset `off + 64 j` from `esp = E` zeroed, `ecx` at `E + 64 j`, and ZF set
if `j = 0`. -/
theorem bodyW_run (E : BitVec 32) (off b L j : Nat) (hb : b ≤ off) (hj : off + 64 * (j + 1) ≤ b + L)
    (hq : E.toNat + b + L ≤ 2 ^ 32) (u : State) (h0 : u.xmm .xmm0 = 0) (h1 : u.gpr .esp = E)
    (hc : u.gpr .ecx = E + BitVec.ofNat 32 (64 * (j + 1)))
    (hw : (⟨E.setWidth 64 + BitVec.ofNat 64 b, L⟩ : Region) ∈ u.wr) :
    ∃ u', execBlock isa (loopBody off) u = some (u', bodyTrW E off j) ∧
      u'.mem = zeroOn (E.setWidth 64) (off + 64 * j) (off + 64 * (j + 1)) u.mem ∧
      u'.gpr .ecx = E + BitVec.ofNat 32 (64 * j) ∧ u'.zf = some (j == 0) ∧ WKeep u u' := by
  have eP : u.gpr .ecx - (64 : BitVec 32) = E + BitVec.ofNat 32 (64 * j) := by
    rw [hc, show 64 * (j + 1) = 64 * j + 64 by omega_using [], BitVec.ofNat_add, ← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  generalize hp : E + BitVec.ofNat 32 (64 * j) = p at eP
  -- `sub ecx, 64`
  have e₁ : exec (.alu .sub .ecx (.imm 64) : Instr) u = some
      ((arithFlags u (u.gpr .ecx - 64) (decide ((u.gpr .ecx).toNat < (64 : BitVec 32).toNat))
        (subOverflow (u.gpr .ecx) 64 (u.gpr .ecx - 64))).setReg .ecx (u.gpr .ecx - 64)) := by
    simp only [reduceExec, execAlu, readSrc, Option.bind_some]
  generalize hs₁ : ((arithFlags u (u.gpr .ecx - 64) (decide ((u.gpr .ecx).toNat < (64 : BitVec 32).toNat))
        (subOverflow (u.gpr .ecx) 64 (u.gpr .ecx - 64))).setReg .ecx (u.gpr .ecx - 64)) = s₁ at e₁
  have c₁ : s₁.gpr .ecx = p := by rw [← hs₁, RegUpd.gpr_setReg_self, eP]
  have k₁ : WKeep u s₁ := by
    subst hs₁
    exact ⟨fun r hr => by rw [RegUpd.gpr_setReg_of_ne _ _ hr]; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have x₁ : s₁.xmm .xmm0 = 0 := by rw [k₁.xmm, h0]
  have w₁ : (⟨E.setWidth 64 + BitVec.ofNat 64 b, L⟩ : Region) ∈ s₁.wr := by rw [k₁.wr]; exact hw
  have sp₁ : s₁.gpr .esp = E := by rw [k₁.gpr .esp (by decide), h1]
  rw [← hp] at c₁
  -- the four stores
  generalize ha₀ : (E + BitVec.ofNat 32 (64 * j) + BitVec.ofNat 32 off).setWidth 64 = a₀
  generalize ha₁ : (E + BitVec.ofNat 32 (64 * j) + BitVec.ofNat 32 (off + 16)).setWidth 64 = a₁
  generalize ha₂ : (E + BitVec.ofNat 32 (64 * j) + BitVec.ofNat 32 (off + 32)).setWidth 64 = a₂
  generalize ha₃ : (E + BitVec.ofNat 32 (64 * j) + BitVec.ofNat 32 (off + 48)).setWidth 64 = a₃
  have e₂ := movdquStore_run (d := off) c₁ (inW (o := off) hq (by omega_using [hb]) (by omega_using [hj]) w₁)
  rw [ha₀] at e₂
  have e₃ := movdquStore_run' (d := off + 16) (m := s₁.mem.writeW a₀ (s₁.xmm .xmm0)) c₁
    (inW (o := off + 16) hq (by omega_using [hb]) (by omega_using [hj]) w₁)
  rw [ha₁] at e₃
  have e₄ := movdquStore_run' (d := off + 32) (m := (s₁.mem.writeW a₀ (s₁.xmm .xmm0)).writeW a₁ (s₁.xmm .xmm0)) c₁
    (inW (o := off + 32) hq (by omega_using [hb]) (by omega_using [hj]) w₁)
  rw [ha₂] at e₄
  have e₅ := movdquStore_run' (d := off + 48)
    (m := ((s₁.mem.writeW a₀ (s₁.xmm .xmm0)).writeW a₁ (s₁.xmm .xmm0)).writeW a₂ (s₁.xmm .xmm0)) c₁
    (inW (o := off + 48) hq (by omega_using [hb]) (by omega_using [hj]) w₁)
  rw [ha₃] at e₅
  generalize hm : (((s₁.mem.writeW a₀ (s₁.xmm .xmm0)).writeW a₁ (s₁.xmm .xmm0)).writeW a₂
      (s₁.xmm .xmm0)).writeW a₃ (s₁.xmm .xmm0) = m₅ at e₅
  -- `cmp ecx, esp`
  have e₆ : exec (.alu .cmp .ecx (.reg .esp) : Instr) { s₁ with mem := m₅ } = some
      (arithFlags { s₁ with mem := m₅ } (s₁.gpr .ecx - s₁.gpr .esp)
        (decide ((s₁.gpr .ecx).toNat < (s₁.gpr .esp).toNat))
        (subOverflow (s₁.gpr .ecx) (s₁.gpr .esp) (s₁.gpr .ecx - s₁.gpr .esp))) := by
    simp only [reduceExec, execAlu, readSrc, Option.bind_some]
  refine ⟨arithFlags { s₁ with mem := m₅ } (s₁.gpr .ecx - s₁.gpr .esp)
        (decide ((s₁.gpr .ecx).toNat < (s₁.gpr .esp).toNat))
        (subOverflow (s₁.gpr .ecx) (s₁.gpr .esp) (s₁.gpr .ecx - s₁.gpr .esp)), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [loopBody, execBlock, e₁, e₂, e₃, e₄, e₅, e₆, Option.map_some, bodyTrW, List.append_nil]
    simp [addrs, srcAddrs, State.ea, c₁]
  · show m₅ = _
    have mm₁ : s₁.mem = u.mem := by rw [← hs₁]; rfl
    have hA : ∀ d, d ≤ 48 → (E + BitVec.ofNat 32 (64 * j) + BitVec.ofNat 32 (off + d)).setWidth 64 =
        E.setWidth 64 + BitVec.ofNat 64 (off + 64 * j + d) := fun d hd => by
      rw [addrW (by omega_using [hq, hj, hb, hd]), show 64 * j + (off + d) = off + 64 * j + d by omega_using []]
    have hA0 := hA 0 (by decide)
    have hz := zeroOn_write4 (E.setWidth 64) (off + 64 * j) (by omega_using [hj, hq]) u.mem
    simp only [Nat.add_zero] at hA0 hz
    rw [← hm, x₁, mm₁, ← ha₀, ← ha₁, ← ha₂, ← ha₃, hA0, hA 16 (by decide), hA 32 (by decide), hA 48 (by decide),
      hz, show off + 64 * j + 64 = off + 64 * (j + 1) by omega_using []]
  · show s₁.gpr .ecx = _
    rw [c₁, hp]
  · show some ((s₁.gpr .ecx - s₁.gpr .esp) == 0) = _
    rw [c₁, sp₁, BitVec.add_comm E, BitVec.add_sub_cancel]
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · rfl
    · have hne : BitVec.ofNat 32 (64 * j) ≠ 0 := fun h => by
        have e := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hj, hq])] at e
        simp at e; omega_using [e, hpos]
      rw [beq_false_of_ne hne, beq_false_of_ne (Nat.pos_iff_ne_zero.mp hpos)]
  · exact k₁.trans ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The trace of `wipeL`'s loop from `ecx = E + 64 (j + 1)`. -/
def loopTrW (E : BitVec 32) (off : Nat) : Nat → List Leak
  | 0 => bodyTrW E off 0 ++ [.branch false]
  | j + 1 => bodyTrW E off (j + 1) ++ .branch true :: loopTrW E off j

/-- `wipeL`'s loop from `ecx = E + 64 (j + 1)` zeroes the `64 (j + 1)` bytes
at offset `off` from `esp = E`. -/
theorem loopW_run (E : BitVec 32) (off b L : Nat) (hb : b ≤ off) (hq : E.toNat + b + L ≤ 2 ^ 32) :
    ∀ (j : Nat) (u : State), off + 64 * (j + 1) ≤ b + L → u.xmm .xmm0 = 0 → u.gpr .esp = E →
      u.gpr .ecx = E + BitVec.ofNat 32 (64 * (j + 1)) →
      (⟨E.setWidth 64 + BitVec.ofNat 64 b, L⟩ : Region) ∈ u.wr →
      ∃ u', Exec isa (.loop (.block (loopBody off)) .ne) u (loopTrW E off j) u' ∧
        u'.mem = zeroOn (E.setWidth 64) off (off + 64 * (j + 1)) u.mem ∧ WKeep u u'
  | 0, u, hj, h0, h1, hc, hw => by
    obtain ⟨u', e, hm, -, hz, hk⟩ := bodyW_run E off b L 0 hb hj hq u h0 h1 hc hw
    refine ⟨u', .loopExit (.block e) ?_, by rw [hm]; rfl, hk⟩
    show u'.zf.map (!·) = some false
    rw [hz]; rfl
  | j + 1, u, hj, h0, h1, hc, hw => by
    obtain ⟨u₁, e, hm, hc₁, hz, hk⟩ := bodyW_run E off b L (j + 1) hb hj hq u h0 h1 hc hw
    obtain ⟨u', e', hm', hk'⟩ := loopW_run E off b L hb hq j u₁ (by omega_using [hj]) (by rw [hk.xmm, h0])
      (by rw [hk.gpr .esp (by decide), h1]) hc₁ (by rw [hk.wr]; exact hw)
    refine ⟨u', .loopNext (.block e) ?_ e', ?_, hk.trans hk'⟩
    · show u₁.zf.map (!·) = some true
      rw [hz]; rfl
    · rw [hm', hm, zeroOn_zeroOn' _ (by omega_using []) (by omega_using [])]

/-- The trace of `wipeL off words` from a state whose `esp` is `E`. -/
def wipeTraceL (E : BitVec 32) (off words : Nat) (lp : Bool := true) (lm : Nat := Impl.StackScratch.X86.loopMin) : List Leak :=
  if lp = true ∧ lm ≤ words / 4 ∧ 4 ≤ words / 4 ∧ words < 2 ^ 20 then
    (wipeTrace16 E (off + 64 * (words / 16)) (words / 4 % 4) ++ wipeTrace4 E (off + 16 * (words / 4)) (words % 4)) ++
      (loopTrW E off (words / 16 - 1) ++ [])
  else wipeTrace E off words

/-- `wipeL off words` from `u`, whose `esp` is `E`, which may write the `L`
bytes at offset `b` from `E`, the `4 words` bytes at offset `off` among
them: it zeroes those, leaves `xmm0` and `ecx` zero, and changes nothing
else but the flags. -/
theorem wipeL_zero {lp : Bool} {lm : Nat} (E : BitVec 32) (off words b L : Nat) (hb : b ≤ off) (hL : off + 4 * words ≤ b + L)
    (hq : E.toNat + b + L ≤ 2 ^ 32) (u : State) (h1 : u.gpr .esp = E)
    (hw : (⟨E.setWidth 64 + BitVec.ofNat 64 b, L⟩ : Region) ∈ u.wr) :
    ∃ u', Exec isa (wipeL off words lp lm) u (wipeTraceL E off words lp lm) u' ∧
      u'.mem = zeroOn (E.setWidth 64) off (off + 4 * words) u.mem ∧ WKeep (wipeRegs u) u' ∧
      u'.gpr .ecx = 0 := by
  unfold wipeL wipeTraceL
  split
  · rename_i hl
    have hl' : 4 ≤ words / 4 := hl.2.2.1
    obtain ⟨k, hk⟩ : ∃ k, words / 16 = k + 1 := ⟨words / 16 - 1, by omega_using [hl']⟩
    have hsp : (wipeRegs u).gpr .esp = E := (wipeRegs_gpr (by decide)).trans h1
    -- the stores above the loop's bytes
    have he₁ := wipeStores16_zero E (off + 64 * (words / 16)) (words / 4 % 4) b L (by omega_using [hb])
      (by omega_using [hL]) hq (wipeRegs u) (wipeRegs_xmm0 u) hsp (by rw [wipeRegs_wr]; exact hw)
      (words / 4 % 4) (Nat.le_refl _)
    have he₂ := wipeStores_zero E (off + 16 * (words / 4)) (words % 4) b L (by omega_using [hb])
      (by omega_using [hL]) hq
      { wipeRegs u with mem := (zeroOn (E.setWidth 64) (off + 64 * (words / 16))
          (off + 64 * (words / 16) + 16 * (words / 4 % 4)) (wipeRegs u).mem) }
      (wipeRegs_ecx u) hsp (by rw [show ({ wipeRegs u with mem := _ } : State).wr = u.wr from rfl]; exact hw)
      (words % 4) (Nat.le_refl _)
    have e₀ : execBlock isa [.xop (.bin .pxor .xmm0 .xmm0), .mov .ecx (.imm 0)] u = some (wipeRegs u, []) := by
      simp [execBlock, isa, exec, readSrc, Option.map_some, addrs, srcAddrs, wipeRegs, XOp.exec, XBinOp.eval,
        BitVec.xor_self]
    generalize hM : zeroOn (E.setWidth 64) (off + 64 * (k + 1)) (off + 4 * words) u.mem = M
    have hM' : zeroOn (E.setWidth 64) (off + 16 * (words / 4))
        (off + 16 * (words / 4) + 4 * (words % 4))
        (zeroOn (E.setWidth 64) (off + 64 * (words / 16)) (off + 64 * (words / 16) + 16 * (words / 4 % 4))
          (wipeRegs u).mem) = M := by
      rw [← hM, wipeRegs_mem, show off + 64 * (words / 16) + 16 * (words / 4 % 4) = off + 16 * (words / 4) by
          omega_using [], zeroOn_zeroOn _ (by omega_using []) (by omega_using []),
        show off + 16 * (words / 4) + 4 * (words % 4) = off + 4 * words by omega_using [], hk]
    -- `mov ecx, esp; add ecx, 64 (k + 1)`
    generalize hv : (BitVec.ofNat 32 (64 * (k + 1)) : BitVec 32) = v
    generalize hW : ({ wipeRegs u with mem := M } : State) = W
    have hWsp : W.gpr .esp = E := by rw [← hW]; exact hsp
    generalize hs : (arithFlags (W.setReg .ecx (W.gpr .esp)) (W.gpr .esp + v)
        (decide (2 ^ 32 ≤ (W.gpr .esp).toNat + v.toNat)) (addOverflow (W.gpr .esp) v (W.gpr .esp + v))).setReg
        .ecx (W.gpr .esp + v) = s
    have e₃ : execBlock isa [.mov .ecx (.reg .esp), .alu .add .ecx (.imm v)] W = some (s, []) := by
      rw [← hs]
      simp only [execBlock, isa, reduceExec, execAlu, readSrc, Option.map_some, Option.bind_some, addrs,
        srcAddrs, List.map_nil, List.nil_append, RegUpd.gpr_setReg_self]
    have ks : WKeep W s := by
      subst hs
      exact ⟨fun r hr => by rw [RegUpd.gpr_setReg_of_ne _ _ hr]; exact RegUpd.gpr_setReg_of_ne _ _ hr,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have eH : execBlock isa (wipeHead off words) u =
        some (s, wipeTrace16 E (off + 64 * (words / 16)) (words / 4 % 4) ++
          wipeTrace4 E (off + 16 * (words / 4)) (words % 4)) := by
      rw [wipeHead, show (.xop (.bin .pxor .xmm0 .xmm0) :: .mov .ecx (.imm 0) ::
          (wipeStores16 (off + 64 * (words / 16)) (words / 4 % 4) ++
            wipeStores (off + 16 * (words / 4)) (words % 4) ++
            [.mov .ecx (.reg .esp), .alu .add .ecx (.imm (BitVec.ofNat 32 (64 * (words / 16))))]) : List Instr) =
          [.xop (.bin .pxor .xmm0 .xmm0), .mov .ecx (.imm 0)] ++
            (wipeStores16 (off + 64 * (words / 16)) (words / 4 % 4) ++
              (wipeStores (off + 16 * (words / 4)) (words % 4) ++
                [.mov .ecx (.reg .esp), .alu .add .ecx (.imm (BitVec.ofNat 32 (64 * (words / 16))))])) by
          simp only [List.cons_append, List.nil_append, List.append_assoc],
        execBlock_append, e₀, Option.bind_some, execBlock_append, he₁, Option.bind_some, execBlock_append, he₂,
        Option.bind_some, hM', hW, hk, hv, e₃]
      simp only [Option.map_some, List.nil_append, List.append_nil]
    have cs : s.gpr .ecx = E + BitVec.ofNat 32 (64 * (k + 1)) := by
      rw [← hs, RegUpd.gpr_setReg_self, hWsp, hv]
    have kWs : WKeep (wipeRegs u) s := by
      rw [← hW] at ks
      exact (WKeep.mem _ _).trans ks
    obtain ⟨u₁, e₂, hm, k₁⟩ := loopW_run E off b L hb hq k s (by omega_using [hL, hk])
      (by rw [kWs.xmm]; exact wipeRegs_xmm0 u) (by rw [kWs.gpr .esp (by decide), hsp]) cs
      (by rw [kWs.wr, wipeRegs_wr]; exact hw)
    have e₄ : execBlock isa [.mov .ecx (.imm 0)] u₁ = some (u₁.setReg .ecx 0, []) := by
      simp only [execBlock, isa, reduceExec, readSrc, Option.map_some, addrs, srcAddrs, List.map_nil,
        List.nil_append]
    refine ⟨_, ?_, ?_, (kWs.trans k₁).trans
      ⟨fun r hr => RegUpd.gpr_setReg_of_ne _ _ hr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      RegUpd.gpr_setReg_self _ _ _⟩
    · rw [show words / 16 - 1 = k by omega_using [hk]]
      exact .seq (.block eH) (.seq e₂ (.block e₄))
    · show u₁.mem = _
      have hsm : s.mem = M := by rw [← hs, ← hW]; rfl
      rw [hm, hsm, ← hM]
      exact zeroOn_zeroOn' _ (by omega_using []) (by omega_using [hk]) _
  · exact ⟨_, .block (wipe_zero E off words b L hb hL hq u h1 hw), rfl, WKeep.mem _ _, wipeRegs_ecx u⟩

theorem wipeL_noSp {lp : Bool} {lm : Nat} (off words : Nat) : NoSp (wipeL off words lp lm : Prog isa) := by
  intro i hi
  unfold wipeL at hi
  split at hi
  · simp only [instrs, List.mem_append] at hi
    rcases hi with hi | hi | hi
    · simp only [wipeHead, List.mem_cons, List.mem_append, wipeStores, wipeStores16, List.mem_map,
        List.mem_range, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | ((⟨k, -, rfl⟩ | ⟨k, -, rfl⟩) | rfl | rfl) <;> rfl
    · simp only [loopBody, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · simp only [List.mem_singleton] at hi; subst hi; rfl
  · exact wipe_noSp _ _ i hi

theorem wipeL_stackUse {lp : Bool} {lm : Nat} (off words : Nat) : stackUse (wipeL off words lp lm : Prog isa) = 0 := by
  unfold wipeL; split <;> rfl

theorem wipeStores_all (off w : Nat) : (wipeStores off w).all (fun i => !isa.writesSp i) = true := by
  rw [List.all_eq_true]; intro i hi
  simp only [wipeStores, List.mem_map] at hi
  obtain ⟨k, -, rfl⟩ := hi; rfl

theorem wipeStores16_all (off w : Nat) : (wipeStores16 off w).all (fun i => !isa.writesSp i) = true := by
  rw [List.all_eq_true]; intro i hi
  simp only [wipeStores16, List.mem_map] at hi
  obtain ⟨k, -, rfl⟩ := hi; rfl

/-- `wipeL` writes no `esp`, whatever its sizes. -/
theorem wipeL_all {lp : Bool} {lm : Nat} (off words : Nat) : (wipeL off words lp lm : Prog isa).all (fun i => !isa.writesSp i) = true := by
  unfold wipeL
  split
  · simp only [Code.all, wipeHead, List.all_cons, List.all_append, wipeStores_all, wipeStores16_all,
      Bool.true_and, Bool.and_true]
    rfl
  · simp only [Code.all, wipe, List.all_cons, List.all_append, wipeStores_all, wipeStores16_all,
      Bool.and_true]
    rfl

end VG.X86.Scrub

namespace VG.X86

open VG.Impl.StackScratch.X86 VG.X86.Scrub

section
variable {sig : Sig} {nm : String} {e : Elem} {n : Nat}
  {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits} {wa : Bool}
  {stack bytes words : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

/-- Code verified for a function whose last argument, on the stack, is a
scratch buffer of `n` elements `e`, with `stack` bytes of stack, is verified
for the function without it, which allocates the buffer in a frame of
`bytes` more bytes of stack and zeroes its first `words` doublewords after
the code (`withStackScratchWiped`), if its precondition, postcondition and leak
read memory only within the function's buffers (`hpre`, `hpost`,
`hpostOut`, `hleak`, which holds of no leak): the postcondition reads the
memory on return only there when the precondition holds (`hpostOut`). -/
theorem Verified.stackScratchWipedPre {c : Prog isa} {lp : Bool} {lm : Nat}
    (h : Verified target c (Sig.scratchContract abi sig nm e n pre post wa stack leak))
    (hb : 8 + 4 * slots sig + n * e.size ≤ bytes ∧ bytes < 4096 ∧ bytes % 4 = 0)
    (hsp : c.allInstrs (fun i => !Taint.clobbers i .esp) = true) (hd : stackUse c ≤ stack)
    (hw : 4 * words ≤ n * e.size)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + bytes)).pre s)
    (hl : Sig.noLists sig.params = true := by decide)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak := by trivial) :
    Verified target (withStackScratchWiped bytes (slots sig) words c lp lm)
      (sig.contract abi pre post wa (stack + bytes) leak) := by
  obtain ⟨hcor, hct, -⟩ := h
  have hpreL : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂ :=
    fun vs m₁ m₂ hl hb _ => hpre vs m₁ m₂ hl hb
  have hnsp : NoSp c := fun i hi => by
    rw [Code.allInstrs_eq, List.all_eq_true] at hsp
    simpa using hsp i hi
  have hnsp' : NoSp (.seq c (wipeL (8 + 4 * slots sig) words lp lm) : Prog isa) := fun i hi => by
    simp only [instrs, List.mem_append] at hi
    rcases hi with hi | hi
    · exact hnsp i hi
    · exact wipeL_noSp _ _ i hi
  have hd' : stackUse (.seq c (wipeL (8 + 4 * slots sig) words lp lm) : Prog isa) ≤ stack := by
    simp only [stackUse, wipeL_stackUse]; omega_using [hd]
  -- The buffer, in 64 bits, from the frame's base `E - bytes`.
  have hR : ∀ s, (sig.contract abi pre post wa (stack + bytes) leak).pre s →
      (s.gpr .esp - BitVec.ofNat 32 bytes + BitVec.ofNat 32 (8 + 4 * slots sig)).setWidth 64 =
        (s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (bytes - (8 + 4 * slots sig)) ∧
      stack + bytes ≤ (s.gpr .esp).toNat := fun s hs => by
    have hs' := hs
    rw [pre_stack hl] at hs'
    obtain ⟨⟨hst, -⟩, -⟩ := hs'
    exact ⟨sub_add_setWidth (by omega_using [hb]) (by omega_using [hst]), by omega_using [hst]⟩
  -- The buffer is below the stack the contract without it reserves, so apart
  -- from its buffers.
  have hdisj : ∀ s, (sig.contract abi pre post wa (stack + bytes) leak).pre s →
      ∀ b ∈ Sig.bufs sig.params (stackArgs sig s),
        b.1.Disjoint ⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (bytes - (8 + 4 * slots sig)),
          n * e.size⟩ := by
    intro s hs b hb'
    have h0 := (hR s hs).2
    rw [pre_stack hl] at hs
    obtain ⟨⟨hst, -⟩, -, -, -, hres, -, -⟩ := hs
    have hbelow : (⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (stack + bytes), stack + bytes⟩ :
        Region) ∈ (⟨(s.gpr .esp).setWidth 64, 4⟩ :: stackBelow ((s.gpr .esp).setWidth 64)
          (stack + bytes) : List Region) := by
      rw [show stack + bytes = (stack + bytes - 1) + 1 by omega_using [hb]]; simp [stackBelow]
    exact (Region.Disjoint.symm (hres _ hbelow b (List.mem_append_left _ hb'))).sub_right
      (below_sub' _ (by omega_using []) (by omega_using [hb]))
  -- Every run is `setArgs`, then the code's run from `narrow`, then the wipe.
  have hrun : ∀ s, (sig.contract abi pre post wa (stack + bytes) leak).pre s → ∃ t s₃ s₄,
      Exec isa c (narrow sig e n bytes wa s) t s₃ ∧
      (Sig.scratchContract abi sig nm e n pre post wa stack leak).post (narrow sig e n bytes wa s) s₃ ∧
      Frame [⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (bytes - (8 + 4 * slots sig)), n * e.size⟩]
        s₃.mem s₄.mem ∧
      s₃.gpr .esp = s.gpr .esp - BitVec.ofNat 32 bytes ∧
      Exec isa (withStackScratchWiped bytes (slots sig) words c lp lm) s
        (setArgsTrace bytes (s.gpr .esp - BitVec.ofNat 32 bytes) (slots sig) ++
          (t ++ wipeTraceL (s₃.gpr .esp) (8 + 4 * slots sig) words lp lm))
        (popState bytes s s₄) ∧
      abiPreserved s (popState bytes s s₄) ∧ Frame [below (s.gpr .esp) bytes] s₄.mem (popState bytes s s₄).mem ∧
      (popState bytes s s₄).gpr .eax = s₃.gpr .eax ∧ (popState bytes s s₄).gpr .edx = s₃.gpr .edx := by
    intro s hs
    obtain ⟨hR64, h0⟩ := hR s hs
    obtain ⟨t, s₃, he, ha, hq⟩ := hcor _ (narrow_pre hb.1 hpreL hs)
    obtain ⟨hesp, -, -, -⟩ := narrow_facts (nm := "") (e := e) (n := n) hb.1 hs
    have hesp₃ : s₃.gpr .esp = s.gpr .esp - BitVec.ofNat 32 bytes :=
      (ha.1 .esp (by simp [calleeSaved])).trans hesp
    have hwr₃ : s₃.wr = (narrow sig e n bytes wa s).wr := (Exec.rdwr he).2
    have hmem : (⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (bytes - (8 + 4 * slots sig)),
        n * e.size⟩ : Region) ∈ s₃.wr := by
      rw [hwr₃, ← hR64]
      simp [narrow, oldRegions]
    have hEn : (s.gpr .esp - BitVec.ofNat 32 bytes).toNat = (s.gpr .esp).toNat - bytes :=
      sub_toNat (by omega_using [h0])
    have hoff : (s.gpr .esp - BitVec.ofNat 32 bytes).setWidth 64 + BitVec.ofNat 64 (8 + 4 * slots sig) =
        (s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (bytes - (8 + 4 * slots sig)) := by
      rw [← hR64]
      exact (addr_eq (by have := (s.gpr .esp).isLt; omega_using [hEn, h0, hb, this])).symm
    obtain ⟨s₄', hex₄, hm₄, hk₄, -⟩ := wipeL_zero (s₃.gpr .esp) (8 + 4 * slots sig) words (8 + 4 * slots sig)
      (n * e.size) (Nat.le_refl _) (by omega_using [hw])
      (by rw [hesp₃]; have := (s.gpr .esp).isLt; omega_using [hEn, h0, hb, this]) s₃ rfl
      (by rw [hesp₃, hoff]; exact hmem)
    have hfr : Frame [⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (bytes - (8 + 4 * slots sig)), n * e.size⟩]
        s₃.mem s₄'.mem := by
      rw [hm₄, hesp₃]
      refine (zeroOn_frame _ (by omega_using [hb, hw]) s₃.mem).sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩
      rw [List.mem_singleton.mp hr, hoff]
      exact Region.sub_prefix (by omega_using [hw])
    have he' := Exec.seq he hex₄
    have ha' : abiPreserved (narrow sig e n bytes wa s) s₄' := by
      refine ⟨fun q hq => ?_, ?_⟩
      · have hq' : q ≠ .ecx := by rintro rfl; simp [calleeSaved] at hq
        rw [hk₄.gpr q hq', wipeRegs_gpr hq']
        exact ha.1 q hq
      · show s₄'.mem.readW _ 32 = _
        rw [hesp, Taint.sub_setWidth (by omega_using [h0])]
        rw [hfr.readW (r := ⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 bytes, 4⟩)
          (Region.contains_self _ _) (fun r' hr' => by
            simp only [List.mem_singleton] at hr'; subst hr'
            exact below_disjoint _ bytes (a := bytes) (b := bytes - (8 + 4 * slots sig))
              (by omega_using []) (by omega_using []) (.inl (by omega_using [hb])) (by omega_using []) (by omega_using [hb]))
          (by decide)]
        have h2 := ha.2
        rwa [hesp, Taint.sub_setWidth (by omega_using [h0])] at h2
    obtain ⟨hex, habi, hm, heax, hedx⟩ := withStackScratch_run hb hnsp' hd' hs he' ha'
    refine ⟨t, s₃, _, he, hq, hfr, hesp₃, hex, habi, hm, ?_, ?_⟩
    · rw [heax, hk₄.gpr .eax (by decide)]; exact wipeRegs_gpr (u := s₃) (r := .eax) (by decide)
    · rw [hedx, hk₄.gpr .edx (by decide)]; exact wipeRegs_gpr (u := s₃) (r := .edx) (by decide)
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, s₃, s₄, -, hq, hfr, -, hex, ha, hm, heax, hedx⟩ := hrun s hs
    refine ⟨_, _, hex, ha, ?_⟩
    rw [post_stack]
    have hq' := (post_stack (sig := sig.withScratch nm e n)
      (pre := Curry.withScratch abi.ptrBits nm e n sig.params pre)
      (post := Curry.withScratch abi.ptrBits nm e n sig.params post)).mp hq
    obtain ⟨-, -, hargs, -⟩ := narrow_facts (nm := nm) (e := e) (n := n) hb.1 hs
    rw [hargs] at hq'
    rw [heax, hedx]
    have hq'' := Eq.mp (congrFun (congrFun (congrFun (Curry.apply_withScratch abi.ptrBits nm e n sig.params
      post _ _ (stackArgs_length sig s)) _) s₃.mem) _) hq'
    have h₃ := hpost _ _ _ _ _ (stackArgs_length sig s) (narrow_agree hb.1 hs) hq''
    have hpr : Curry.apply (sig.words abi.ptrBits) pre (stackArgs sig s) s.mem :=
      ((pre_stack hl).mp hs).2.2.2.2.2.2
    -- The memory on return: after the wipe, which writes only the buffer,
    -- and the `free`, which loses only the frame.
    refine hpostOut _ _ _ _ _ (stackArgs_length sig s) hpr (fun b hb' a ha' => ?_) h₃
    exact ((hm a fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact frame_disj hb.1 hs b hb' a ha').trans (hfr a fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact hdisj s hs b hb' a ha')).symm
  · obtain ⟨u₁, _, _, f₁, _, _, p₁, x₁, _⟩ := hrun s₁ h₁
    obtain ⟨u₂, _, _, f₂, _, _, p₂, x₂, _⟩ := hrun s₂ h₂
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1, p₁, p₂, ((pubL_stack hl).mp hp).1.1,
      hct _ _ _ _ _ _ (narrow_pre hb.1 hpreL h₁) (narrow_pre hb.1 hpreL h₂)
        (narrow_pub hb.1 h₁ h₂ hp hleak.toL) f₁ f₂]

/-- `Verified.stackScratchWipedPre` for a postcondition that reads the memory
on return only within the function's buffers whatever the precondition
(`hpostOut`). -/
theorem Verified.stackScratchWiped {c : Prog isa} {lp : Bool} {lm : Nat}
    (h : Verified target c (Sig.scratchContract abi sig nm e n pre post wa stack leak))
    (hb : 8 + 4 * slots sig + n * e.size ≤ bytes ∧ bytes < 4096 ∧ bytes % 4 = 0)
    (hsp : c.allInstrs (fun i => !Taint.clobbers i .esp) = true) (hd : stackUse c ≤ stack)
    (hw : 4 * words ≤ n * e.size)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + bytes)).pre s)
    (hl : Sig.noLists sig.params = true := by decide)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak := by trivial) :
    Verified target (withStackScratchWiped bytes (slots sig) words c lp lm)
      (sig.contract abi pre post wa (stack + bytes) leak) :=
  Verified.stackScratchWipedPre h hb hsp hd hw hpre hpost
    (fun vs m m₁ m₂ r hl' _ => hpostOut vs m m₁ m₂ r hl') hsat hl hleak

end

end VG.X86
