module

public import VerifiedGarbage.Impl.SlhDsa.X86.Layout
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Framework.X86.Wp
public import VerifiedGarbage.Proof.MlKem.X86.Piece
public import VerifiedGarbage.Proof.Framework.X86.SseTaint
import VerifiedGarbage.Proof.Framework.X86.Reduce
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.CallLay

/-!
# SLH-DSA on x86 (32-bit): what `copyWords` does

`copyWords t d₂ src d₁ w` copies the `4w` bytes at `[src + d₁]` to
`[t + d₂]`, 16 bytes at a time through `xmm1`, then the last `w % 4`
doublewords through `eax` (`Impl/SlhDsa/X86/Layout.lean`). `copyWords_wp`:
the bytes copied, the general-purpose registers but `eax` kept, and memory
changed only within the destination, for two ranges apart, each within one
readable (the source) or writable (the destination) region.

Code with such copies is checked constant time by the analysis of SSE code
(`sseTaint`), as a `Piece` (`pieceSse`, `Piece.taint` with that analysis).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Copy

open VG VG.X86 VG.X86.Wp
open VG.Impl.SlhDsa.X86 (copyWords)

/-- What a copy of `len` bytes from `src` to `dst` does. -/
structure CopyOk (s s' : State) (dst src : Addr) (len : Nat) : Prop where
  gpr : ∀ r, r ≠ .eax → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  bytes : ∀ q < len, s'.mem (dst + BitVec.ofNat 64 q) = s.mem (src + BitVec.ofNat 64 q)
  frame : Frame [⟨dst, len⟩] s.mem s'.mem

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `movdqu x, [b + o]`: only `x` changes. -/
theorem wp_ldx {d : XReg} {b : Reg} {B : BitVec 32} {o : Nat} (hb : s.gpr b = B)
    (hin : InRegions (s.rd ++ s.wr) (addr B o) 16)
    (k : ∀ s', s'.xmm d = s.mem.readW (addr B o) 128 → s'.gpr = s.gpr → s'.mem = s.mem → s'.rd = s.rd →
      s'.wr = s.wr → WP isa (.block is) s' Q) :
    WP isa (.block (.movdquLoad d ⟨b, o⟩ :: is)) s Q :=
  cons (s' := s.setXmm d (s.mem.readW (addr B o) 128))
    (by simp only [reduceExec, State.load128, ea_mk, hb, hin, ite_true, Option.map_some])
    (k _ (by simp [State.setXmm]) rfl rfl rfl rfl)

/-- `movdqu [b + o], x`: only memory changes. -/
theorem wp_stx {b : Reg} {B : BitVec 32} {o : Nat} {r : XReg} (hb : s.gpr b = B)
    (hin : InRegions s.wr (addr B o) 16)
    (k : ∀ s', Mupd s s' (s.mem.writeW (addr B o) (s.xmm r)) → s'.xmm = s.xmm → WP isa (.block is) s' Q) :
    WP isa (.block (.movdquStore ⟨b, o⟩ r :: is)) s Q := by
  refine cons (s' := { s with mem := s.mem.writeW (addr B o) (s.xmm r) }) ?_
    (k _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)
  simp only [reduceExec, State.store128, ea_mk, hb, hin, ite_true]

end

/-- Byte `i` of a little-endian 16-byte read. -/
theorem readW128_byte (m : Mem) (a : Addr) {i : Nat} (hi : i < 16) :
    (m.readW a 128).extractLsb' (8 * i) 8 = m (a + BitVec.ofNat 64 i) := by
  rw [← Mem.extractLsb'_read m a (n := 16) hi]
  simp only [Mem.readW]
  rfl

/-- A 16-byte store, byte by byte. -/
theorem writeW128_apply (m : Mem) (a x : Addr) (v : BitVec 128) :
    m.writeW a v x = if (x - a).toNat < 16 then v.extractLsb' (8 * (x - a).toNat) 8 else m x := by
  simp only [Mem.writeW, Mem.write, Nat.reduceDiv, Nat.reduceMul, BitVec.setWidth_eq]

/-- A 4-byte store, byte by byte. -/
theorem writeW32_apply (m : Mem) (a x : Addr) (v : BitVec 32) :
    m.writeW a v x = if (x - a).toNat < 4 then v.extractLsb' (8 * (x - a).toNat) 8 else m x := by
  simp only [Mem.writeW, Mem.write, Nat.reduceDiv, Nat.reduceMul, BitVec.setWidth_eq]

/-- The copy so far: its first `o` bytes, of a copy of `N`. -/
structure Inv (s : State) (D S : Addr) (N o : Nat) (s' : State) : Prop where
  gpr : ∀ r, r ≠ .eax → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  bytes : ∀ q < o, s'.mem (D + BitVec.ofNat 64 q) = s.mem (S + BitVec.ofNat 64 q)
  frame : Frame [⟨D, N⟩] s.mem s'.mem

/-- `n` more bytes of the copy, from a store of the `n` bytes after the
first `o` of the source in the state before. -/
theorem Inv.step {s s₁ : State} {D S : Addr} {N o n : Nat} (h : Inv s D S N o s₁) (hN : N ≤ 2 ^ 32)
    (hon : o + n ≤ N) (hdis : Region.Disjoint ⟨D, N⟩ ⟨S, N⟩) {s₂ : State}
    (hm : ∀ x, s₂.mem x = if (x - (D + BitVec.ofNat 64 o)).toNat < n then
      s₁.mem (S + BitVec.ofNat 64 o + BitVec.ofNat 64 (x - (D + BitVec.ofNat 64 o)).toNat) else s₁.mem x)
    (hc : Region.Contains ⟨D, N⟩ (D + BitVec.ofNat 64 o) n → Frame [⟨D, N⟩] s₁.mem s₂.mem)
    (hg : ∀ r, r ≠ .eax → s₂.gpr r = s₁.gpr r) (hrd : s₂.rd = s₁.rd) (hwr : s₂.wr = s₁.wr) :
    Inv s D S N (o + n) s₂ := by
  have hsrc : ∀ q < N, s₁.mem (S + BitVec.ofNat 64 q) = s.mem (S + BitVec.ofNat 64 q) := fun q hq =>
    h.frame.bytes (R := ⟨S, N⟩) (by
      intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact hdis.symm)
      (by show N ≤ 2 ^ 64; omega_using [hN]) (by show q < N; omega_using [hq])
  refine ⟨fun r hr => (hg r hr).trans (h.gpr r hr), hrd.trans h.rd, hwr.trans h.wr, fun q hq => ?_, ?_⟩
  · rw [hm]
    rw [Offset.sub_toNat' D (d := o) (e := q) (by omega_using [hon, hN]) (by omega_using [hq, hon, hN])]
    by_cases c : o ≤ q
    · rw [ite_eq_left c, ite_eq_left (show q - o < n by omega_using [hq, c]),
        Offset.add_add, show o + (q - o) = q by omega_using [c], hsrc q (by omega_using [hq, hon])]
    · rw [ite_eq_right c, ite_eq_right (show ¬ 2 ^ 64 + q - o < n by omega_using [hon, hN, c]),
        h.bytes q (by omega_using [c])]
  · exact h.frame.trans (hc (Offset.contains_base _ (by omega_using [hon]) (by omega_using [hon, hN])))

theorem copyWords_split (t : Reg) (d₂ : Nat) (src : Reg) (d₁ w : Nat) :
    copyWords t d₂ src d₁ w =
      (List.range (w / 4)).flatMap (fun i =>
        [.movdquLoad .xmm1 ⟨src, d₁ + 16 * i⟩, .movdquStore ⟨t, d₂ + 16 * i⟩ .xmm1]) ++
      (List.range (w % 4)).flatMap fun i =>
        [.mov .eax (.mem ⟨src, d₁ + 16 * (w / 4) + 4 * i⟩), .store ⟨t, d₂ + 16 * (w / 4) + 4 * i⟩ .eax] := rfl

/-- `copyWords t d₂ src d₁ w`: the `4w` bytes at `[src + d₁]` (at `S`) copied
to `[t + d₂]` (at `D`), the two ranges apart. -/
theorem copyWords_wp {t src : Reg} (ht : t ≠ .eax) (hs : src ≠ .eax) {d₂ d₁ w : Nat} {s : State} {D S : Addr}
    (hD : ∀ j < w, addr (s.gpr t) (d₂ + 4 * j) = D + BitVec.ofNat 64 (4 * j))
    (hS : ∀ j < w, addr (s.gpr src) (d₁ + 4 * j) = S + BitVec.ofNat 64 (4 * j))
    (hdst : InRegions s.wr D (4 * w)) (hsrc : InRegions (s.rd ++ s.wr) S (4 * w))
    (hdis : Region.Disjoint ⟨D, 4 * w⟩ ⟨S, 4 * w⟩) (hw : 4 * w ≤ 2 ^ 32) :
    WP isa (.block (copyWords t d₂ src d₁ w)) s (fun s' => CopyOk s s' D S (4 * w)) := by
  have hq : w / 4 * 4 + w % 4 = w := Nat.div_add_mod' w 4
  -- the rows, through `xmm1`
  have rows : ∀ i ≤ w / 4, WP isa (.block ((List.range i).flatMap (fun i =>
      ([.movdquLoad .xmm1 ⟨src, d₁ + 16 * i⟩, .movdquStore ⟨t, d₂ + 16 * i⟩ .xmm1] : List Instr)))) s
      (Inv s D S (4 * w) (16 * i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact WP.block_nil ⟨fun _ _ => rfl, rfl, rfl, fun q hq => absurd hq (by omega_using []), Frame.refl _ _⟩
    | succ i ih =>
      intro hi
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      refine WP.block_append ((ih (by omega_using [hi])).mono fun s₁ c₁ => ?_)
      have eS : addr (s₁.gpr src) (d₁ + 16 * i) = S + BitVec.ofNat 64 (16 * i) := by
        rw [c₁.gpr _ hs, show 16 * i = 4 * (4 * i) by omega_using [], hS _ (by omega_using [hi, hq])]
      have eD : addr (s₁.gpr t) (d₂ + 16 * i) = D + BitVec.ofNat 64 (16 * i) := by
        rw [c₁.gpr _ ht, show 16 * i = 4 * (4 * i) by omega_using [], hD _ (by omega_using [hi, hq])]
      have l₁ : 16 * i + 16 ≤ 4 * w := by omega_using [hi, hq]
      have hw' : 4 * w < 2 ^ 64 := by omega_using [hw]
      have is₁ : InRegions (s₁.rd ++ s₁.wr) (S + BitVec.ofNat 64 (16 * i)) 16 := by
        rw [c₁.rd, c₁.wr]; exact CallLay.inRegions_sub hsrc l₁ hw'
      have id₁ : InRegions s₁.wr (D + BitVec.ofNat 64 (16 * i)) 16 := by
        rw [c₁.wr]; exact CallLay.inRegions_sub hdst l₁ hw'
      refine wp_ldx (b := src) rfl (by rw [eS]; exact is₁) fun s₂ x₂ g₂ m₂ r₂ w₂ => ?_
      refine wp_stx (b := t) rfl (by rw [g₂, eD, w₂]; exact id₁) fun s₃ u₃ _ => WP.block_nil ?_
      rw [show 16 * (i + 1) = 16 * i + 16 by omega_using []]
      refine c₁.step (n := 16) (by omega_using [hw]) l₁ hdis (fun x => ?_) (fun hc => ?_)
        (fun r _ => by rw [u₃.gpr, g₂]) (by rw [u₃.rd, r₂]) (by rw [u₃.wr, w₂])
      · rw [u₃.mem, x₂, m₂, g₂, eD, eS, writeW128_apply]
        split
        · rename_i hx; rw [readW128_byte _ _ hx]
        · rfl
      · rw [u₃.mem, x₂, m₂, g₂, eD]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ hc
  -- the doublewords left, through `eax`
  have words : ∀ j ≤ w % 4, ∀ s₁, Inv s D S (4 * w) (16 * (w / 4)) s₁ →
      WP isa (.block ((List.range j).flatMap fun i =>
        ([.mov .eax (.mem ⟨src, d₁ + 16 * (w / 4) + 4 * i⟩), .store ⟨t, d₂ + 16 * (w / 4) + 4 * i⟩ .eax] :
          List Instr))) s₁ (Inv s D S (4 * w) (16 * (w / 4) + 4 * j)) := by
    intro j
    induction j with
    | zero => intro _ s₁ h₁; exact WP.block_nil h₁
    | succ j ih =>
      intro hj s₁ h₁
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      refine WP.block_append ((ih (by omega_using [hj]) s₁ h₁).mono fun s₂ c₂ => ?_)
      have e4 : 16 * (w / 4) + 4 * j = 4 * (4 * (w / 4) + j) := by omega_using []
      have eS : addr (s₂.gpr src) (d₁ + 16 * (w / 4) + 4 * j) = S + BitVec.ofNat 64 (16 * (w / 4) + 4 * j) := by
        rw [c₂.gpr _ hs, Nat.add_assoc, e4, hS _ (by omega_using [hj, hq])]
      have eD : addr (s₂.gpr t) (d₂ + 16 * (w / 4) + 4 * j) = D + BitVec.ofNat 64 (16 * (w / 4) + 4 * j) := by
        rw [c₂.gpr _ ht, Nat.add_assoc, e4, hD _ (by omega_using [hj, hq])]
      have l₂ : 16 * (w / 4) + 4 * j + 4 ≤ 4 * w := by omega_using [hj, hq]
      have hw' : 4 * w < 2 ^ 64 := by omega_using [hw]
      have is₂ : InRegions (s₂.rd ++ s₂.wr) (S + BitVec.ofNat 64 (16 * (w / 4) + 4 * j)) 4 := by
        rw [c₂.rd, c₂.wr]; exact CallLay.inRegions_sub hsrc l₂ hw'
      have id₂ : InRegions s₂.wr (D + BitVec.ofNat 64 (16 * (w / 4) + 4 * j)) 4 := by
        rw [c₂.wr]; exact CallLay.inRegions_sub hdst l₂ hw'
      refine wp_ldm (b := src) rfl (by rw [eS]; exact is₂) fun s₃ u₃ => ?_
      refine wp_stm (b := t) rfl (by rw [u₃.other _ ht, eD, u₃.wr]; exact id₂) fun s₄ u₄ => WP.block_nil ?_
      rw [show 16 * (w / 4) + 4 * (j + 1) = 16 * (w / 4) + 4 * j + 4 by omega_using []]
      refine c₂.step (n := 4) (by omega_using [hw]) l₂ hdis (fun x => ?_) (fun hc => ?_)
        (fun r hr => by rw [u₄.gpr, u₃.other _ hr]) (by rw [u₄.rd, u₃.rd]) (by rw [u₄.wr, u₃.wr])
      · rw [u₄.mem, u₃.gpr, u₃.mem, u₃.other _ ht, eD, eS, writeW32_apply]
        split
        · rename_i hx; rw [← Mem.readW_byte _ _ hx]
        · rfl
      · rw [u₄.mem, u₃.gpr, u₃.mem, u₃.other _ ht, eD]
        exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ hc
  rw [copyWords_split]
  refine WP.block_append ((rows (w / 4) (Nat.le_refl _)).mono fun s₁ h₁ =>
    ((words (w % 4) (Nat.le_refl _) s₁ h₁).mono fun s₂ h₂ => ?_))
  rw [show 16 * (w / 4) + 4 * (w % 4) = 4 * w by omega_using [hq]] at h₂
  exact ⟨h₂.gpr, h₂.rd, h₂.wr, h₂.bytes, h₂.frame⟩

/-! ## Zeroing -/

/-- What zeroing `len` bytes at `dst` does. -/
structure ZeroOk (s s' : State) (dst : Addr) (len : Nat) : Prop where
  gpr : ∀ r, r ≠ .eax → s'.gpr r = s.gpr r
  eax : s'.gpr .eax = 0
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  bytes : ∀ q < len, s'.mem (dst + BitVec.ofNat 64 q) = 0
  frame : Frame [⟨dst, len⟩] s.mem s'.mem

/-- The zeroing so far: its first `o` bytes, of `N`. -/
structure ZInv (s : State) (D : Addr) (N o : Nat) (s' : State) : Prop where
  gpr : ∀ r, r ≠ .eax → s'.gpr r = s.gpr r
  eax : s'.gpr .eax = 0
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  bytes : ∀ q < o, s'.mem (D + BitVec.ofNat 64 q) = 0
  frame : Frame [⟨D, N⟩] s.mem s'.mem

/-- `n` more zero bytes. -/
theorem ZInv.step {s s₁ : State} {D : Addr} {N o n : Nat} (h : ZInv s D N o s₁) (hN : N ≤ 2 ^ 32)
    (hon : o + n ≤ N) {s₂ : State}
    (hm : ∀ x, s₂.mem x = if (x - (D + BitVec.ofNat 64 o)).toNat < n then 0 else s₁.mem x)
    (hc : Region.Contains ⟨D, N⟩ (D + BitVec.ofNat 64 o) n → Frame [⟨D, N⟩] s₁.mem s₂.mem)
    (hg : s₂.gpr = s₁.gpr) (hrd : s₂.rd = s₁.rd) (hwr : s₂.wr = s₁.wr) :
    ZInv s D N (o + n) s₂ := by
  refine ⟨fun r hr => by rw [hg]; exact h.gpr r hr, by rw [hg]; exact h.eax,
    hrd.trans h.rd, hwr.trans h.wr, fun q hq => ?_, ?_⟩
  · rw [hm]
    rw [Offset.sub_toNat' D (d := o) (e := q) (by omega_using [hon, hN]) (by omega_using [hq, hon, hN])]
    by_cases c : o ≤ q
    · rw [ite_eq_left c, ite_eq_left (show q - o < n by omega_using [hq, c])]
    · rw [ite_eq_right c, ite_eq_right (show ¬ 2 ^ 64 + q - o < n by omega_using [hon, hN, c]),
        h.bytes q (by omega_using [c])]
  · exact h.frame.trans (hc (Offset.contains_base _ (by omega_using [hon]) (by omega_using [hon, hN])))

theorem zeroWords_split (t : Reg) (d w : Nat) :
    Impl.SlhDsa.X86.zeroWords t d w =
      ([.mov .eax (.imm 0), .xop (.bin .pxor .xmm0 .xmm0)] : List Instr) ++
      ((List.range (w / 4)).map (fun i => .movdquStore ⟨t, d + 16 * i⟩ .xmm0) ++
      (List.range (w % 4)).map fun i => .store ⟨t, d + 16 * (w / 4) + 4 * i⟩ .eax) := rfl

/-- `zeroWords t d w`: the `4w` bytes at `[t + d]` (at `D`) zeroed, and `eax`. -/
theorem zeroWords_wp {t : Reg} (ht : t ≠ .eax) {d w : Nat} {s : State} {D : Addr}
    (hD : ∀ j < w, addr (s.gpr t) (d + 4 * j) = D + BitVec.ofNat 64 (4 * j))
    (hdst : InRegions s.wr D (4 * w)) (hw : 4 * w ≤ 2 ^ 32) :
    WP isa (.block (Impl.SlhDsa.X86.zeroWords t d w)) s (fun s' => ZeroOk s s' D (4 * w)) := by
  have hq : w / 4 * 4 + w % 4 = w := Nat.div_add_mod' w 4
  have hw' : 4 * w < 2 ^ 64 := by omega_using [hw]
  -- the rows, from `xmm0`
  have rows : ∀ i ≤ w / 4, ∀ s₁, ZInv s D (4 * w) 0 s₁ → s₁.xmm .xmm0 = 0 →
      WP isa (.block ((List.range i).map (fun i => (.movdquStore ⟨t, d + 16 * i⟩ .xmm0 : Instr)))) s₁
      (fun s' => ZInv s D (4 * w) (16 * i) s' ∧ s'.xmm .xmm0 = 0) := by
    intro i
    induction i with
    | zero => intro _ s₁ h₁ x₁; exact WP.block_nil ⟨h₁, x₁⟩
    | succ i ih =>
      intro hi s₁ h₁ x₁
      rw [List.range_succ, List.map_append, List.map_singleton]
      refine WP.block_append ((ih (by omega_using [hi]) s₁ h₁ x₁).mono fun s₂ ⟨c₂, x₂⟩ => ?_)
      have eD : addr (s₂.gpr t) (d + 16 * i) = D + BitVec.ofNat 64 (16 * i) := by
        rw [c₂.gpr _ ht, show 16 * i = 4 * (4 * i) by omega_using [], hD _ (by omega_using [hi, hq])]
      have l : 16 * i + 16 ≤ 4 * w := by omega_using [hi, hq]
      refine wp_stx (b := t) (r := .xmm0) rfl (by rw [eD, c₂.wr]; exact CallLay.inRegions_sub hdst l hw')
        fun s₃ u₃ x₃ => WP.block_nil ⟨?_, by rw [x₃, x₂]⟩
      rw [show 16 * (i + 1) = 16 * i + 16 by omega_using []]
      refine c₂.step (n := 16) hw l (fun x => ?_) (fun hc => ?_) u₃.gpr u₃.rd u₃.wr
      · rw [u₃.mem, eD, writeW128_apply, x₂]
        split
        · simp
        · rfl
      · rw [u₃.mem, eD]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ hc
  -- the doublewords left, from `eax`
  have words : ∀ j ≤ w % 4, ∀ s₁, ZInv s D (4 * w) (16 * (w / 4)) s₁ →
      WP isa (.block ((List.range j).map fun i =>
        (.store ⟨t, d + 16 * (w / 4) + 4 * i⟩ .eax : Instr))) s₁ (ZInv s D (4 * w) (16 * (w / 4) + 4 * j)) := by
    intro j
    induction j with
    | zero => intro _ s₁ h₁; exact WP.block_nil h₁
    | succ j ih =>
      intro hj s₁ h₁
      rw [List.range_succ, List.map_append, List.map_singleton]
      refine WP.block_append ((ih (by omega_using [hj]) s₁ h₁).mono fun s₂ c₂ => ?_)
      have e4 : 16 * (w / 4) + 4 * j = 4 * (4 * (w / 4) + j) := by omega_using []
      have eD : addr (s₂.gpr t) (d + 16 * (w / 4) + 4 * j) = D + BitVec.ofNat 64 (16 * (w / 4) + 4 * j) := by
        rw [c₂.gpr _ ht, Nat.add_assoc, e4, hD _ (by omega_using [hj, hq])]
      have l : 16 * (w / 4) + 4 * j + 4 ≤ 4 * w := by omega_using [hj, hq]
      refine wp_stm (b := t) (r := .eax) rfl (by rw [eD, c₂.wr]; exact CallLay.inRegions_sub hdst l hw')
        fun s₃ u₃ => WP.block_nil ?_
      rw [show 16 * (w / 4) + 4 * (j + 1) = 16 * (w / 4) + 4 * j + 4 by omega_using []]
      refine c₂.step (n := 4) hw l (fun x => ?_) (fun hc => ?_) u₃.gpr u₃.rd u₃.wr
      · rw [u₃.mem, eD, writeW32_apply, c₂.eax]
        split
        · simp
        · rfl
      · rw [u₃.mem, eD]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ hc
  rw [zeroWords_split, List.cons_append, List.cons_append, List.nil_append]
  refine wp_movi fun s₁ u₁ => cons (s' := s₁.setXmm .xmm0 (s₁.xmm .xmm0 ^^^ s₁.xmm .xmm0)) rfl ?_
  have h₁ : ZInv s D (4 * w) 0 (s₁.setXmm .xmm0 (s₁.xmm .xmm0 ^^^ s₁.xmm .xmm0)) :=
    ⟨fun r hr => u₁.other r hr, u₁.gpr, u₁.rd, u₁.wr, fun q hq => absurd hq (by omega_using []),
      by rw [show (s₁.setXmm .xmm0 (s₁.xmm .xmm0 ^^^ s₁.xmm .xmm0)).mem = s₁.mem from rfl, u₁.mem]; exact Frame.refl _ _⟩
  refine WP.block_append ((rows (w / 4) (Nat.le_refl _) _ h₁ (by simp [State.setXmm])).mono fun s₂ ⟨h₂, _⟩ =>
    ((words (w % 4) (Nat.le_refl _) s₂ h₂).mono fun s₃ h₃ => ?_))
  rw [show 16 * (w / 4) + 4 * (w % 4) = 4 * w by omega_using [hq]] at h₃
  exact ⟨h₃.gpr, h₃.eax, h₃.rd, h₃.wr, h₃.bytes, h₃.frame⟩

end VG.Proof.SlhDsa.X86.Copy

namespace VG.Proof.SlhDsa.X86

open VG VG.X86 VG.Proof.MlKem.X86

/-- `Piece.taint` with the analysis of SSE code (`sseTaint`): code the
analysis proves constant time from the registers `R`, which correctness
determines from public data. -/
theorem pieceSse {Pre : State → Prop} {Pub : State → State → Prop} {A B : State → State → Prop} {c : Prog isa}
    (R : List Reg) (hw : ∀ s₀ s, Pre s₀ → A s₀ s → WP isa c s (B s₀))
    (hR : ∀ s₀ s₀' s s', Pre s₀ → Pre s₀' → Pub s₀ s₀' → A s₀ s → A s₀' s' → ∀ r ∈ R, s.gpr r = s'.gpr r)
    {hc : Taint.Hint VG.X86.Taint.T} (h : (VG.X86.sseTaint.check (τr R) c hc).isSome = true) :
    Piece Pre Pub A B c where
  wp := hw
  ct _ _ h₀ h₀' hp :=
    RelCT.taint (A := VG.X86.sseTaint) (τr R) (fun _ _ ⟨a, a'⟩ => agree_regs (hR _ _ _ _ h₀ h₀' hp a a')) h

end VG.Proof.SlhDsa.X86
